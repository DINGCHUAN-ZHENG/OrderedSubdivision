/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

/-! Ordered affine simplices, indexed by their number of vertices. The
empty tuple gives the augmentation. The alternating differential and cone
are integral. Barycentric subdivision is defined by coning the subdivided
boundary and commutes with the differential in every dimension. -/

@[expose] public section
noncomputable section
namespace OrderedSubdivision.Ordered
variable {X : Type*}
abbrev Chain (X : Type*) (n : ℕ) := (Fin n → X) →₀ ℤ

def basis {n : ℕ} (t : Fin n → X) : Chain X n := Finsupp.single t 1

def cone (x : X) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n+1) :=
  Finsupp.lmapDomain ℤ ℤ ((fun v : Fin n → X => Fin.cons x v))

theorem cone_basis (x : X) {n : ℕ} (v : Fin n → X) :
    cone x n (basis v) = basis (Fin.cons x v) := by simp [cone,basis,Finsupp.mapDomain_single]

def diff : (n : ℕ) → Chain X (n+1) →ₗ[ℤ] Chain X n :=
  Nat.rec (motive := fun n => Chain X (n+1) →ₗ[ℤ] Chain X n)
    (Finsupp.linearCombination ℤ fun t => basis (Fin.tail t))
    (fun n prev => Finsupp.linearCombination ℤ fun t =>
      basis (Fin.tail t) - cone (t 0) n (prev (basis (Fin.tail t))))

theorem diff_cons {n : ℕ} (x : X) (s : Fin (n+1) → X) :
    diff (n+1) (basis (Fin.cons x s)) = basis s - cone x n (diff n (basis s)) := by
  simp [diff,basis,Fin.tail_cons]

theorem diff_cone (n : ℕ) (x : X) (c : Chain X (n+1)) :
    diff (n+1) (cone x (n+1) c) = c - cone x n (diff n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]; abel
  | single s k =>
    have e : Finsupp.single s k = k • basis s := by simp [basis]
    rw [e,map_smul,map_smul,cone_basis,diff_cons,map_smul,map_smul,smul_sub]

theorem diff_cone_zero (x : X) (c : Chain X 0) : diff 0 (cone x 0 c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s k => simp [diff,cone,basis,Finsupp.mapDomain_single]

theorem diff_squared (n : ℕ) (c : Chain X (n+2)) : diff n (diff (n+1) c) = 0 := by
  induction n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,←Fin.cons_self_tail s,diff_cons,map_sub,diff_cone_zero,sub_self,smul_zero]
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,←Fin.cons_self_tail s,diff_cons,map_sub,diff_cone,ih,map_zero,sub_zero,sub_self,smul_zero]

variable (bary : (n : ℕ) → (Fin (n+1) → X) → X)

def subdivide : (n : ℕ) → Chain X n →ₗ[ℤ] Chain X n :=
  Nat.rec (motive := fun n => Chain X n →ₗ[ℤ] Chain X n)
    (LinearMap.id)
    (fun n prev => Finsupp.linearCombination ℤ fun t => cone (bary n t) n (prev (diff n (basis t))))

theorem subdivide_basis (n : ℕ) (t : Fin (n+1) → X) : subdivide bary (n+1) (basis t) =
    cone (bary n t) n (subdivide bary n (diff n (basis t))) := by
  simp [subdivide,basis]

theorem boundary_subdivision (n : ℕ) (c : Chain X (n+1)) :
    diff n (subdivide bary (n+1) c) = subdivide bary n (diff n c) := by
  induction n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,map_smul,map_smul,subdivide_basis,diff_cone_zero]
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,map_smul,map_smul,subdivide_basis,diff_cone,ih,diff_squared,map_zero,map_zero,sub_zero]

end OrderedSubdivision.Ordered
