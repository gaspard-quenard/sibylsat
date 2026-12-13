FROM ubuntu:22.04

# Install required packages for building SibylSat and its dependencies
RUN apt-get update && apt-get install -y \
    bash \
    g++ \
    cmake \
    make \
    flex \
    zlib1g-dev \
    wget \
    bison \
    zip \
    gengetopt \
    git \
    && apt-get clean

# Clone and build SibylSat
ARG BRANCH=bugfixes
RUN git clone --depth 1 --branch ${BRANCH} https://github.com/gaspard-quenard/sibylsat.git /sibylsat
WORKDIR /sibylsat
RUN make

# Run the planner on files mounted in /data
WORKDIR /data
ENTRYPOINT ["/sibylsat/sibylsat"]
