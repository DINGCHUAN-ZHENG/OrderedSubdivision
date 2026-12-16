/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import OrderedSubdivision.Mesh
public import OrderedSubdivision.Support

/-! Every simplex in the actual support of an ordered barycentric subdivision
satisfies the contraction estimate, including simplices remaining after
coefficient cancellation. The estimate iterates on integral chains. -/

@[expose] public section
noncomputable section
namespace OrderedSubdivision
open Ordered
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average (n : ℕ) (t : Fin (n+1) → E) : E := center Finset.univ t

theorem average_in {S : Set E} (hs : Convex ℝ S) (n : ℕ) (t : Fin (n+1) → E) (h : ∀ j, t j ∈ S) :
    average n t ∈ S := by
  have e := hs.centerMass_mem (t := Finset.univ) (w := fun _ : Fin (n+1) => (1:ℝ))
    (z := t) (fun _ _ => zero_le_one) (by simp; positivity) (fun i _ => h i)
  simpa [Finset.centerMass,average,center] using e

def bounded (n : ℕ) (r : ℝ) : Submodule ℤ (Chain E n) :=
  Finsupp.supported ℤ ℤ {t | ∀ i j, dist (t i) (t j) ≤ r}

omit [NormedSpace ℝ E] in
private theorem cone_bounded (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (x : E) (c : Chain E n)
    (hc : c ∈ bounded n r) (hb : c ∈ carried (Metric.closedBall x r) n) : cone x n c ∈ bounded (n+1) r := by
  let both : Set (Fin n → E) := {t | ∀ i j, dist (t i) (t j) ≤ r} ∩ {t | ∀ i, t i ∈ Metric.closedBall x r}
  have hboth : c ∈ Finsupp.supported ℤ ℤ both := fun _ h => ⟨hc h,hb h⟩
  apply map_supported _ _ _ _ hboth
  intro t ht
  rw [cone_basis]
  apply Finsupp.single_mem_supported
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simpa using hr
    · exact (dist_comm x (t j') ▸ ht.2 j')
  · refine Fin.cases ?_ (fun j' => ?_) j
    · exact ht.2 i'
    · exact ht.1 i' j'

private theorem all_near (N n : ℕ) (hn : n+1 ≤ N+1) (t : Fin (n+1) → E) {D : ℝ}
    (ht : ∀ i j, dist (t i) (t j) ≤ D) (j : Fin (n+1)) :
    t j ∈ Metric.closedBall (average n t) ((N:ℝ)/(N+1)*D) := by
  have e := simplex_mesh (Finset.singleton_nonempty j) (Finset.subset_univ _) N
    (by simpa using hn : (Finset.univ : Finset (Fin (n+1))).card ≤ N+1)
    (v := t) (fun i _ k _ => ht i k)
  simpa [Metric.mem_closedBall, average, center,dist_comm] using e

theorem subdivision_diameter_basis (N n : ℕ) (hn : n ≤ N+1) {D : ℝ} (hd : 0 ≤ D)
    (t : Fin n → E) (ht : ∀ i j, dist (t i) (t j) ≤ D) :
    subdivide average n (basis t) ∈ bounded n ((N:ℝ)/(N+1)*D) := by
  let r := (N:ℝ)/(N+1)*D
  change subdivide average n (basis t) ∈ bounded n r
  induction n with
  | zero =>
    apply Finsupp.single_mem_supported
    intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [subdivide_basis]
    apply cone_bounded n r (by dsimp [r]; positivity)
    · rw [diff_basis,map_sum]
      apply Submodule.sum_mem
      intro j _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (ih (by omega) _ fun i k => ht (j.succAbove i) (j.succAbove k))
    · exact subdivide_carried average (average_in (convex_closedBall _ _)) _
        (diff_carried n (carried_basis (all_near N n hn t ht)))

theorem subdivision_diameter (n : ℕ) {D : ℝ} (hd : 0 ≤ D) {c : Chain E (n+1)} (hc : c ∈ bounded (n+1) D) :
    subdivide average (n+1) c ∈ bounded (n+1) ((n:ℝ)/(n+1)*D) :=
  map_supported _ _ _ (fun t ht => subdivision_diameter_basis n (n+1) (le_refl _) hd t ht) hc

theorem iterated_diameter (n k : ℕ) {D : ℝ} (hd : 0 ≤ D) {c : Chain E (n+1)}
    (hc : c ∈ bounded (n+1) D) :
    (subdivide average (n+1))^[k] c ∈ bounded (n+1) (((n:ℝ)/(n+1))^k*D) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    simpa only [mul_assoc] using subdivision_diameter n (by positivity) ih

/-- Every tuple with nonzero coefficient eventually has mesh below ε.
The same iteration threshold works for all tuples and all later iterations. -/
theorem eventually_small (n : ℕ) {D : ℝ} (hd : 0 ≤ D) {c : Chain E (n+1)}
    (hc : c ∈ bounded (n+1) D) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ ((subdivide average (n+1))^[k] c).support,
      ∀ i j, dist (t i) (t j) < ε := by
  have hlt : (n : ℝ)/(n+1) < 1 :=
    (div_lt_one (by positivity)).2 (by linarith)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).mul_const D
  rw [zero_mul] at lim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds he))
  refine ⟨K, fun k hk t ht i j => ?_⟩
  have h := iterated_diameter n k hd hc
  rw [bounded, Finsupp.mem_supported] at h
  exact lt_of_le_of_lt (h (show t ∈ _ from ht) i j) (hK k hk)

end OrderedSubdivision
