/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import OrderedSubdivision.Homotopy

/-! The ordered differential satisfies the alternating face formula.
Subdivision and its homotopy commute with maps preserving the chosen centers. -/

@[expose] public section
noncomputable section
namespace OrderedSubdivision.Ordered
variable {X Y : Type*}

private theorem face_zero {n : ℕ} (v : Fin (n+1) → X) :
    v ∘ (0:Fin (n+1)).succAbove = Fin.tail v := rfl

private theorem face_succ {n : ℕ} (j : Fin (n+1)) (s : Fin (n+2) → X) :
    s ∘ j.succ.succAbove = Fin.cons (s 0) (Fin.tail s ∘ j.succAbove) := by
  funext i; refine Fin.cases ?_ (fun k => ?_) i
  · change s (j.succ.succAbove 0) = _; rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)]; rfl
  · simp only [Function.comp_apply,Fin.succ_succAbove_succ,Fin.cons_succ,Fin.tail]

theorem diff_basis (n : ℕ) (s : Fin (n+1) → X) : diff n (basis s) =
    ∑ j : Fin (n+1), (-1:ℤ)^j.val • basis (s ∘ j.succAbove) := by
  induction n with
  | zero => simp [diff,basis]
  | succ n ih =>
    have e := diff_cons (s 0) (Fin.tail s)
    rw [Fin.cons_self_tail] at e
    rw [e,Fin.sum_univ_succ,face_zero,ih,map_sum]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
      face_succ,map_smul,cone_basis,Finset.sum_neg_distrib,sub_eq_add_neg]

def vertices (f : X → Y) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  Finsupp.lmapDomain ℤ ℤ (fun v => f ∘ v)

@[simp] theorem vertices_basis (f : X → Y) {n : ℕ} (s : Fin n → X) :
    vertices f n (basis s) = basis (f ∘ s) := by simp [vertices,basis,Finsupp.mapDomain_single]

theorem vertices_diff (f : X → Y) (n : ℕ) (c : Chain X (n+1)) :
    vertices f n (diff n c) = diff n (vertices f (n+1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s k =>
    have e : Finsupp.single s k = k • basis s := by simp [basis]
    rw [e,map_smul,map_smul,map_smul,map_smul,vertices_basis,diff_basis,diff_basis,map_sum]
    simp only [map_smul,vertices_basis]; rfl

theorem vertices_cone (f : X → Y) (x : X) (n : ℕ) (c : Chain X n) :
    vertices f (n+1) (cone x n c) = cone (f x) n (vertices f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s k =>
    have e : Finsupp.single s k = k • basis s := by simp [basis]
    rw [e,map_smul,map_smul,map_smul,map_smul,cone_basis,vertices_basis,vertices_basis,cone_basis]
    congr 2; funext j; exact Fin.cases rfl (fun _ => rfl) j

variable (bx : (n : ℕ) → (Fin (n+1) → X) → X) (byCenter : (n : ℕ) → (Fin (n+1) → Y) → Y)
    (f : X → Y) (aff : ∀ n v, f (bx n v) = byCenter n (f ∘ v))

include aff in
theorem vertices_subdivision (n : ℕ) (c : Chain X n) :
    vertices f n (subdivide bx n c) = subdivide byCenter n (vertices f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,map_smul,map_smul,vertices_basis,subdivide_basis,subdivide_basis,
        vertices_cone,ih,vertices_diff,vertices_basis,aff]

include aff in
theorem vertices_homotopy (n : ℕ) (c : Chain X n) :
    vertices f (n+1) (homotopy bx n c) = homotopy byCenter n (vertices f n c) := by
  induction n with
  | zero => simp [homotopy]
  | succ n ih =>
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single s k =>
      have e : Finsupp.single s k = k • basis s := by simp [basis]
      rw [e,map_smul,map_smul,map_smul,map_smul,vertices_basis,homotopy_basis bx s,homotopy_basis byCenter (f ∘ s),vertices_cone]
      simp only [map_sub,vertices_subdivision bx byCenter f aff,ih,vertices_diff,vertices_basis,aff]

end OrderedSubdivision.Ordered
