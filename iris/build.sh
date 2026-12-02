#!/usr/bin/env sh
# The Iris development, kept apart from the core (theories/ does not depend on Iris).
# Needs Iris and std++ (both ship with the Rocq Platform 9.1).
set -e
cd "$(dirname "$0")"
coqc Guard.v
