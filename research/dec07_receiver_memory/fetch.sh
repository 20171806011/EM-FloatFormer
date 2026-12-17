#!/usr/bin/env bash
set -euo pipefail
curl -fsSL --retry 2 --max-time 45 --max-filesize 620000 \
    https://data.4tu.nl/file/48e1331b-91df-4e1a-906b-b0a0e9d16c74/1cc7f8b6-34f0-4dd0-8b85-d9cce253d2df \
    -o "${1:-single_scs_results.zip}"
