/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import OrderedSubdivision.Chains

/-! A chain homotopy between the identity and the recursive ordered
subdivision. The carrier theorem in Support requires that the chosen
centers preserve the specified vertex set. -/

@[expose] public section
noncomputable section
namespace OrderedSubdivision.Ordered
variable {X : Type*} (bary : (n : ℕ) → (Fin (n+1) → X) → X)

def homotopy : (n : ℕ) → Chain X n →ₗ[ℤ] Chain X (n+1) :=
  Nat.rec (motive := fun n => Chain X n →ₗ[ℤ] Chain X (n+1))
    (0)
    (fun n prev => Finsupp.linearCombination ℤ fun t =>
      cone (bary n t) (n+1) (basis t - subdivide bary (n+1) (basis t) - prev (diff n (basis t))))

theorem homotopy_basis {n : ℕ} (t : Fin (n+1) → X) :
    homotopy bary (n+1) (basis t) = cone (bary n t) (n+1)
      (basis t - subdivide bary (n+1) (basis t) - homotopy bary n (diff n (basis t))) := by
  simp [homotopy,basis]

theorem subdivision_homotopic (n : ℕ) (c : Chain X (n+1)) :
    diff (n+1) (homotopy bary (n+1) c) + homotopy bary n (diff n c) = c - subdivide bary (n+1) c := by
  induction n with
  | zero =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add] at *; rw [add_add_add_comm,ha,hb]; abel
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,map_smul,map_smul,map_smul,←smul_add,←smul_sub]
      congr 1
      rw [homotopy_basis,diff_cone]
      have hzero (w : Chain X 0) : homotopy bary 0 w = 0 := rfl
      have hid (w : Chain X 0) : subdivide bary 0 w = w := rfl
      rw [hzero,sub_zero,add_zero,map_sub,boundary_subdivision,hid,sub_self,map_zero,sub_zero]
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add] at *; rw [add_add_add_comm,ha,hb]; abel
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,map_smul,map_smul,map_smul,←smul_add,←smul_sub]
      congr 1
      have e2 := ih (diff (n+1) (basis s))
      rw [diff_squared,map_zero,add_zero] at e2
      rw [homotopy_basis,diff_cone]
      simp only [map_sub,boundary_subdivision,e2,sub_self,map_zero]
      abel

end OrderedSubdivision.Ordered
