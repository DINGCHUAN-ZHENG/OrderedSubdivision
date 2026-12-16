/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic

/-! Diameter control for the actual vertices of barycentric subdivision.
Two comparable nonempty faces of an n-simplex have barycenters at distance
at most n/(n+1) times its original diameter. -/

@[expose] public section
noncomputable section
open Finset
namespace OrderedSubdivision
variable {I E : Type*} [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def center (s : Finset I) (v : I → E) : E := (s.card : ℝ)⁻¹ • ∑ i ∈ s, v i

omit [DecidableEq I] in
private theorem mass_center (s : Finset I) (hs : s.Nonempty) (v : I → E) :
    (s.card : ℝ) • center s v = ∑ i ∈ s, v i := by
  have hn : (s.card:ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [center,smul_smul,hn]

omit [DecidableEq I] in
private theorem centered_sum (s : Finset I) (hs : s.Nonempty) (v : I → E) :
    ∑ i ∈ s, (v i-center s v) = 0 := by
  rw [sum_sub_distrib,sum_const,←Nat.cast_smul_eq_nsmul ℝ,mass_center s hs v,sub_self]

omit [DecidableEq I] in
theorem vertex_center {s t : Finset I} (hs : s.Nonempty) (hst : s ⊆ t) {v : I → E} {D : ℝ}
    (h : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D) {j : I} (hj : j ∈ t) :
    dist (v j) (center s v) ≤ D := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have e : (s.card:ℝ) • (v j - center s v) = ∑ i ∈ s, (v j-v i) := by
    rw [smul_sub,mass_center s hs v,sum_sub_distrib,sum_const,Nat.cast_smul_eq_nsmul]
  have hb := norm_sum_le_of_le s (fun i hi => (dist_eq_norm (v j) (v i)) ▸ h j hj i (hst hi))
  rw [←e,norm_smul,sum_const,Real.norm_eq_abs,abs_of_pos hp,nsmul_eq_mul] at hb
  rw [dist_eq_norm]; exact (mul_le_mul_iff_right₀ hp).mp hb

theorem nested_centers {s t : Finset I} (hs : s.Nonempty) (hst : s ⊆ t) {v : I → E} {D : ℝ}
    (h : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D) :
    dist (center t v) (center s v) ≤ ((t.card-s.card : ℕ):ℝ) / t.card * D := by
  have ht := hs.mono hst
  have hp : 0 < (t.card:ℝ) := by exact_mod_cast ht.card_pos
  have he : (t.card:ℝ) • (center t v-center s v) = ∑ i ∈ t\s, (v i-center s v) := by
    calc
      _ = ∑ i ∈ t, (v i-center s v) := by
        rw [smul_sub,mass_center t ht v,sum_sub_distrib,sum_const,Nat.cast_smul_eq_nsmul]
      _ = _ := by
        rw [←sum_sdiff hst,centered_sum s hs v,add_zero]
  have hb := norm_sum_le_of_le (t\s) (fun i hi => (dist_eq_norm (v i) (center s v)) ▸
    vertex_center hs hst h (mem_sdiff.mp hi).1)
  rw [←he,norm_smul,sum_const,Real.norm_eq_abs,abs_of_pos hp,nsmul_eq_mul,card_sdiff_of_subset hst] at hb
  rw [dist_eq_norm]
  calc _ ≤ (((t.card-s.card:ℕ):ℝ)*D) / t.card := (le_div_iff₀ hp).mpr (by simpa [mul_comm] using hb)
       _ = _ := by ring

theorem simplex_mesh {s t : Finset I} (hs : s.Nonempty) (hst : s ⊆ t) (n : ℕ) (ht : t.card ≤ n+1)
    {v : I → E} {D : ℝ} (h : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D) :
    dist (center t v) (center s v) ≤ (n:ℝ)/(n+1)*D := by
  obtain ⟨j,hj⟩ := hs
  have hd : 0≤D := by simpa using h j (hst hj) j (hst hj)
  have pos : 0 < (t.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨j,hst hj⟩)
  refine (nested_centers ⟨j,hj⟩ hst h).trans (mul_le_mul_of_nonneg_right ?_ hd)
  have one : 1 ≤ (s.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨j,hj⟩)
  have limit : (t.card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast ht
  rw [Nat.cast_sub (card_le_card hst)]
  apply (div_le_div_iff₀ pos (by positivity : (0:ℝ)<n+1)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr one) (show (0:ℝ) ≤ n+1 by positivity)]

end OrderedSubdivision
