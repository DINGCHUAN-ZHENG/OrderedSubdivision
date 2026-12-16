/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import OrderedSubdivision.Faces
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Carrier control for subdivision and the homotopy on finitely supported
ordered chains. When the center of every tuple in a set P also belongs
to P, subdivision and the homotopy preserve chains carried by P. -/

@[expose] public section
noncomputable section
namespace OrderedSubdivision.Ordered
variable {X : Type*}

def carried (P : Set X) (n : ℕ) : Submodule ℤ (Chain X n) :=
  Finsupp.supported ℤ ℤ {v | ∀ i, v i ∈ P}

theorem carried_basis {P : Set X} {n : ℕ} {v : Fin n → X} (h : ∀ i, v i ∈ P) :
    basis v ∈ carried P n := Finsupp.single_mem_supported ℤ 1 h

theorem map_supported {n : ℕ} {Y : Type*} [AddCommGroup Y] [Module ℤ Y]
    (F : Chain X n →ₗ[ℤ] Y) (P : Set (Fin n → X)) (Q : Submodule ℤ Y)
    (basis_mem : ∀ v ∈ P, F (basis v) ∈ Q) {c : Chain X n} (hc : c ∈ Finsupp.supported ℤ ℤ P) :
    F c ∈ Q := by
  have hle : Finsupp.supported ℤ ℤ P ≤ Q.comap F := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    exact basis_mem v hv
  exact hle hc

theorem cone_carried {P : Set X} {x : X} (hx : x ∈ P) (n : ℕ) {c : Chain X n}
    (hc : c ∈ carried P n) : cone x n c ∈ carried P (n+1) := by
  apply map_supported _ _ _ _ hc
  intro v hv
  rw [cone_basis]
  apply carried_basis
  intro j
  exact Fin.cases hx (fun i => hv i) j

theorem diff_carried {P : Set X} (n : ℕ) {c : Chain X (n+1)} (hc : c ∈ carried P (n+1)) :
    diff n c ∈ carried P n := by
  apply map_supported _ _ _ _ hc
  intro t ht
  rw [diff_basis]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (carried_basis fun j => ht (i.succAbove j))

variable (bary : (n : ℕ) → (Fin (n+1) → X) → X) {P : Set X}
  (hb : ∀ n v, (∀ i, v i ∈ P) → bary n v ∈ P)

include hb in
theorem subdivide_carried (n : ℕ) {c : Chain X n} (hc : c ∈ carried P n) :
    subdivide bary n c ∈ carried P n := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    apply map_supported _ _ _ _ hc
    intro t ht
    rw [subdivide_basis]
    exact cone_carried (hb n t ht) n (ih (diff_carried n (carried_basis ht)))

include hb in
theorem homotopy_carried (n : ℕ) {c : Chain X n} (hc : c ∈ carried P n) :
    homotopy bary n c ∈ carried P (n+1) := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    apply map_supported _ _ _ _ hc
    intro t ht
    rw [homotopy_basis]
    apply cone_carried (hb n t ht)
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (carried_basis ht)
      (subdivide_carried bary hb _ (carried_basis ht))) (ih (diff_carried n (carried_basis ht)))

end OrderedSubdivision.Ordered
