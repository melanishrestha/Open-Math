#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
lake test
exec lake env lean -DwarningAsError=true ../integrations/mission-proofs/Goals.lean
