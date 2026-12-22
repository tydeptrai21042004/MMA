/-
Copyright (c) 2026 Tran Kim Huong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tran Kim Huong
-/
import HFLean
import Lean.Util.CollectAxioms

/-!
# Axiom check

Checks that every declaration of the library depends only on Lean's standard axioms. In particular,
no declaration uses `sorry`, directly or indirectly. Run `lake build`, then

    lake env lean scripts/CheckAxioms.lean

The command fails if another axiom is used.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames
  let mut decls : Array Name := #[]
  let mut theorems := 0
  for (name, info) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      -- auxiliary declarations are reached through the declarations that use them
      if (`HFLean).isPrefixOf modules[idx.toNat]! && !name.isInternalDetail then
        decls := decls.push name
        if info matches .thmInfo _ then theorems := theorems + 1
  if decls.isEmpty then throwError "no declarations found"
  -- the visited set is shared, so the library is traversed only once
  let mut state : CollectAxioms.State := {}
  let mut bad : Array MessageData := #[]
  for name in decls do
    let seen := state.axioms
    state := (((CollectAxioms.collect name).run env).run state).2
    for ax in state.axioms do
      unless seen.contains ax || allowed.contains ax do
        bad := bad.push m!"{ax}, used by {name}"
  unless bad.isEmpty do throwError "axioms not allowed: {bad}"
  logInfo m!"{theorems} theorems checked; axioms used: {state.axioms}"
