cmake_minimum_required(VERSION 3.11.4)
project (sibylsat)

set(CMAKE_CXX_STANDARD 20)


if(NOT IPASIRSOLVER)
    set(IPASIRSOLVER "glucose4")
endif()
if(NOT IPASIRDIR)
    set(IPASIRDIR "${CMAKE_CURRENT_SOURCE_DIR}/lib")
endif()

# Build-specific compile options

set(MY_DEFINITIONS IPASIRSOLVER=\"${IPASIRSOLVER}\")
if(CMAKE_BUILD_TYPE MATCHES DEBUG)
    set(MY_DEFINITIONS ${MY_DEFINITIONS} LILOTANE_VERSION=\"dbg-${IPASIRSOLVER}\")
    set(MY_DEBUG_OPTIONS "-rdynamic -g -ggdb") 
else()
    set(MY_DEFINITIONS ${MY_DEFINITIONS} LILOTANE_VERSION=\"rls-${IPASIRSOLVER}\")
    set(MY_DEBUG_OPTIONS "-rdynamic -g -ggdb") 
    #set(BASE_COMPILEFLAGS -flto)
endif()

if(LILOTANE_USE_ASAN)
    set(MY_DEBUG_OPTIONS "${MY_DEBUG_OPTIONS} -fno-omit-frame-pointer -fsanitize=address -static-libasan") 
endif()


# Libraries and includes

link_directories(lib ${IPASIRDIR}/${IPASIRSOLVER} build)
set(BASE_LIBS ${MPI_CXX_LIBRARIES} ${MPI_CXX_LINK_FLAGS} m z)
set(BASE_INCLUDES ${MPI_CXX_INCLUDE_PATH} src)
if(EXISTS ${IPASIRDIR}/${IPASIRSOLVER}/LIBS)
    message(STATUS "${IPASIRDIR}/${IPASIRSOLVER}/LIBS exists")
    file(READ ${IPASIRDIR}/${IPASIRSOLVER}/LIBS SOLVERLIBS)
else()
    message(STATUS "${IPASIRDIR}/${IPASIRSOLVER}/LIBS does not exist")
    # Assume that dummy functions are required
    set(SOLVERLIBS "-ldummyfuncs")
endif()


# If using UWrMaxSat with IPAMIR, update includes and libraries
if("${IPASIRSOLVER}" STREQUAL "uwrmaxsat")
    set(IPAMIRDIR "${CMAKE_CURRENT_SOURCE_DIR}/lib")
    include_directories(${IPAMIRDIR})
    link_directories(${IPAMIRDIR})
    set(SOLVERLIBS "-luwrmaxsat")
    add_compile_definitions(USE_IPAMIR)
endif()

# Source files (without main.cpp)

set(BASE_SOURCES
    src/algo/arg_iterator.cpp src/algo/domination_resolver.cpp src/algo/fact_analysis.cpp src/preprocessing/method_effect_analyzer.cpp src/algo/network_traversal.cpp src/algo/operation_domain_analyzer.cpp src/algo/planner.cpp src/algo/q_constant_manager.cpp src/algo/tree_expander.cpp src/algo/plan_writer.cpp src/algo/retroactive_pruning.cpp src/algo/separate_tasks_scheduler.cpp
    src/data/action.cpp src/data/action_costs.cpp src/data/ground_fact_index.cpp src/data/htn_instance.cpp src/preprocessing/htn_instance_builder.cpp src/data/htn_op.cpp src/data/htn_statistics.cpp src/data/position.cpp src/data/reduction.cpp src/data/signature.cpp src/data/substitution.cpp src/data/mutex_groups.cpp src/data/tdg.cpp
    src/preprocessing/panda_ground_problem_loader.cpp src/preprocessing/lifted_problem_normalizer.cpp src/parser/panda_parser.cpp src/parser/panda_lifted_problem_reader.cpp
    src/preprocessing/lifted_mutex_group_grounder.cpp src/preprocessing/macro_action_compiler.cpp src/preprocessing/mutex_loader.cpp src/preprocessing/problem_preprocessor.cpp
    src/sat/binary_amo.cpp src/sat/decoder.cpp src/sat/encoding.cpp src/sat/plan_optimizer.cpp src/sat/sat_interface.cpp src/sat/variable_allocator.cpp src/sat/variable_provider.cpp
    src/util/log.cpp src/util/names.cpp src/util/params.cpp src/util/process_utils.cpp src/util/project_utils.cpp src/util/random.cpp src/util/statistics.cpp src/util/timer.cpp
)


# Base library for Lilotane

add_library(lotane STATIC ${BASE_SOURCES})
target_include_directories(lotane PRIVATE ${BASE_INCLUDES})
target_compile_options(lotane PRIVATE ${BASE_COMPILEFLAGS})

add_compile_definitions("PROJECT_ROOT_DIR=${CMAKE_SOURCE_DIR}")

# Executable

add_executable(sibylsat src/main.cpp)
target_include_directories(sibylsat PRIVATE ${BASE_INCLUDES})
target_compile_options(sibylsat PRIVATE ${BASE_COMPILEFLAGS})
target_compile_definitions(sibylsat PRIVATE ${MY_DEFINITIONS})

if("${SOLVERLIBS}" MATCHES ".*dummyfuncs.*")
    # "dummyfuncs" library for unimplemented extra IPASIR functions
    add_library(dummyfuncs
        STATIC lib/dummyfuncs/dummyfuncs.cpp
    )
endif()
if("${IPASIRSOLVER}" STREQUAL "uwrmaxsat")
    target_link_libraries(sibylsat lotane ${BASE_LIBS} ${SOLVERLIBS})
else()
    if("${SOLVERLIBS}" MATCHES ".*[A-Za-z].*")
        target_link_libraries(sibylsat lotane ${BASE_LIBS} ipasir${IPASIRSOLVER} ${SOLVERLIBS})
    else()
        target_link_libraries(sibylsat lotane ${BASE_LIBS} ipasir${IPASIRSOLVER})
    endif()
endif()


# PandaPIparser

add_custom_target(parser COMMAND bash ${CMAKE_SOURCE_DIR}/lib/parser/fetch_and_build.sh)
add_dependencies(lotane parser)


# PandaPiGrounder

add_custom_target(grounder COMMAND bash ${CMAKE_SOURCE_DIR}/lib/grounder/fetch_and_build.sh)
add_dependencies(lotane grounder)


# Solver library

add_custom_target(solverlib cd .. && cd ${IPASIRDIR}/${IPASIRSOLVER}/ && [ ! -f fetch_and_build.sh ] || bash fetch_and_build.sh)
add_dependencies(sibylsat solverlib)


# Global debug flags

add_definitions("${MY_DEBUG_OPTIONS}")
SET(CMAKE_EXE_LINKER_FLAGS "${CMAKE_EXE_LINKER_FLAGS} ${MY_DEBUG_OPTIONS}")



enable_testing()

add_executable(test_arg_iterator src/test/test_arg_iterator.cpp)
target_include_directories(test_arg_iterator PRIVATE ${BASE_INCLUDES})
target_compile_options(test_arg_iterator PRIVATE ${BASE_COMPILEFLAGS})
target_link_libraries(test_arg_iterator ${BASE_LIBS} lotane)
add_test(NAME test_arg_iterator COMMAND test_arg_iterator)

add_executable(test_literal_tree src/test/test_literal_tree.cpp)
target_include_directories(test_literal_tree PRIVATE ${BASE_INCLUDES})
add_test(NAME test_literal_tree COMMAND test_literal_tree)

add_executable(test_domination_resolver src/test/test_domination_resolver.cpp)
target_include_directories(test_domination_resolver PRIVATE ${BASE_INCLUDES})
target_compile_options(test_domination_resolver PRIVATE ${BASE_COMPILEFLAGS})
target_link_libraries(test_domination_resolver ${BASE_LIBS} lotane)
add_test(NAME test_domination_resolver COMMAND test_domination_resolver)

# Instances whose only plan an unsound domination would lose (src/test/domination/*/domain.hddl)
foreach(case shared_parameter sibling_values ancestor_parameter)
    add_test(NAME test_domination_${case} COMMAND sibylsat
            ${CMAKE_SOURCE_DIR}/src/test/domination/${case}/domain.hddl ${CMAKE_SOURCE_DIR}/src/test/domination/${case}/problem.hddl -vp=1)
    set_tests_properties(test_domination_${case} PROPERTIES PASS_REGULAR_EXPRESSION "Plan has been verified" RUN_SERIAL TRUE TIMEOUT 60)
endforeach()

# The rule on recursive methods and its fallback (src/test/recursion/repeated_method/domain.hddl): the only plan repeats
# a method below itself with the same arguments, so the first search ends without a plan and the second one, with one
# repetition allowed, finds it. In the problem without plan the second search ends with the proof.
add_test(NAME test_recursion_one_repetition COMMAND sibylsat
        ${CMAKE_SOURCE_DIR}/src/test/recursion/repeated_method/domain.hddl ${CMAKE_SOURCE_DIR}/src/test/recursion/repeated_method/one_repetition.hddl -vp=1)
set_tests_properties(test_recursion_one_repetition PROPERTIES PASS_REGULAR_EXPRESSION "Searching again with 1 repetition.*Plan has been verified" RUN_SERIAL TRUE TIMEOUT 60)
add_test(NAME test_recursion_no_plan COMMAND sibylsat
        ${CMAKE_SOURCE_DIR}/src/test/recursion/repeated_method/domain.hddl ${CMAKE_SOURCE_DIR}/src/test/recursion/repeated_method/no_plan.hddl)
set_tests_properties(test_recursion_no_plan PROPERTIES PASS_REGULAR_EXPRESSION "Searching again with 1 repetition.*Problem is impossible" RUN_SERIAL TRUE TIMEOUT 60)


# Optimal mode (MaxSAT build): a method whose three actions are compiled into one macro action, and the method into
# that action, must weigh three actions; the optimal plan uses the other method, with two
# (src/test/costs/macro_under_method)
if("${IPASIRSOLVER}" STREQUAL "uwrmaxsat")
    add_test(NAME test_costs_macro_under_method_optimal COMMAND sibylsat
            ${CMAKE_SOURCE_DIR}/src/test/costs/macro_under_method/domain.hddl ${CMAKE_SOURCE_DIR}/src/test/costs/macro_under_method/problem.hddl -optimal=1 -vp=1)
    set_tests_properties(test_costs_macro_under_method_optimal PROPERTIES PASS_REGULAR_EXPRESSION "counted length of 2\\)" RUN_SERIAL TRUE TIMEOUT 60)
endif()

# Optimal mode (MaxSAT build): a method that the macro compiler splits into cases must weigh what the method weighs;
# the optimal plan goes through it, with three actions, and not through the other method, with four
# (src/test/costs/macro_case)
if("${IPASIRSOLVER}" STREQUAL "uwrmaxsat")
    add_test(NAME test_costs_macro_case_optimal COMMAND sibylsat
            ${CMAKE_SOURCE_DIR}/src/test/costs/macro_case/domain.hddl ${CMAKE_SOURCE_DIR}/src/test/costs/macro_case/problem.hddl -optimal=1 -vp=1)
    set_tests_properties(test_costs_macro_case_optimal PROPERTIES PASS_REGULAR_EXPRESSION "counted length of 3\\)" RUN_SERIAL TRUE TIMEOUT 60)
endif()
add_executable(test_macro_action_cases src/test/test_macro_action_cases.cpp)
target_include_directories(test_macro_action_cases PRIVATE ${BASE_INCLUDES})
target_link_libraries(test_macro_action_cases ${BASE_LIBS} lotane)
add_test(NAME test_macro_action_cases COMMAND test_macro_action_cases)
