module

public import YMFlow.M3.Proofs.Ends.Cfg
public import YMFlow.Lib.Misc.RL2

/-!
# l.ends, helper: the decay of a density along the edges of a graph

`Ed dS c K A E D`: the density `D` is at most `A Π_r(1 + |x_r|)^K exp(-c Σ_{(r,r') ∈ E}|x_r - x_{r'}|)`, `x_r` the position of the slot `r`.
Such bounds multiply, with the edges put together (`Ed.mul`), and go over to more slots (`Ed.pull`). If the edges connect the slots,
the density decays in the distance of any two slots (`Ed.dec`), linearly in the amplitude.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.Lib.Ward
open YMFlow.Lib.Misc (enorm4_nonneg)

variable {N : ℕ} {S : Type} {dS : SiteData S} {I J : Type}

/-- The product of the weights `1 + |x_r|` of the slots. -/
@[expose] def wg [Fintype I] (dS : SiteData S) (g : I → S × LieIdx N) : ℝ := ∏ r, (1 + enorm4 (dS.pos (g r).1))

/-- The length of the edges. -/
@[expose] def el (dS : SiteData S) (E : List (I × I)) (g : I → S × LieIdx N) : ℝ :=
  (E.map fun e => enorm4 (dS.pos (g e.1).1 - dS.pos (g e.2).1)).sum

/-- The bound along the edges `E`. -/
@[expose] def Ed [Fintype I] (dS : SiteData S) (c : ℝ) (K : ℕ) (A : ℝ) (E : List (I × I)) (D : (I → S × LieIdx N) → T3) : Prop :=
  ∀ g, n3 (D g) ≤ A * wg dS g ^ K * Real.exp (-(c * el dS E g))

theorem one_le_wg [Fintype I] (g : I → S × LieIdx N) : 1 ≤ wg dS g :=
  Finset.prod_induction (fun r => 1 + enorm4 (dS.pos (g r).1)) (1 ≤ ·) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun r _ => by linarith [enorm4_nonneg (dS.pos (g r).1)]

theorem el_nonneg (E : List (I × I)) (g : I → S × LieIdx N) : 0 ≤ el dS E g :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact enorm4_nonneg _

theorem edge_le_el {E : List (I × I)} {e : I × I} (he : e ∈ E) (g : I → S × LieIdx N) :
    enorm4 (dS.pos (g e.1).1 - dS.pos (g e.2).1) ≤ el dS E g :=
  List.single_le_sum (fun x hx => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact enorm4_nonneg _) _ (List.mem_map_of_mem he)

/-- The weight of a part of the slots. -/
theorem wg_pull [Fintype I] [Fintype J] {e : J → I} (he : Function.Injective e) (g : I → S × LieIdx N) :
    wg dS (fun r => g (e r)) ≤ wg dS g := by
  classical
  unfold wg
  rw [← Finset.prod_image (s := Finset.univ) (g := e) (f := fun r => 1 + enorm4 (dS.pos (g r).1)) he.injOn]
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image e))]
  have h1 : ∀ r, 1 ≤ 1 + enorm4 (dS.pos (g r).1) := fun r => by linarith [enorm4_nonneg (dS.pos (g r).1)]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun r _ => by linarith [h1 r])
    (Finset.prod_induction (fun r => 1 + enorm4 (dS.pos (g r).1)) (1 ≤ ·) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun r _ => h1 r)

namespace Ed

variable [Fintype I] [Fintype J] {c c' : ℝ} {K K' : ℕ} {A A' : ℝ} {E E' : List (I × I)} {D D' : (I → S × LieIdx N) → T3}

end Ed

/-! ## Connected graphs -/

/-- The slots which the edges connect with `r₁`. -/
@[expose] def Reach (E : List (I × I)) (r₁ : I) : I → Prop := Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) r₁

theorem reach_dist {E : List (I × I)} {r₁ r : I} (h : Reach E r₁ r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : I → S × LieIdx N, enorm4 (dS.pos (g r).1 - dS.pos (g r₁).1) ≤ M * el dS E g := by
  induction h with
  | refl => exact ⟨0, le_rfl, fun g => by rw [sub_self, YMFlow.Lib.Misc.enorm4_zero, zero_mul]⟩
  | @tail a b _ hab ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨M + 1, by positivity, fun g => ?_⟩
    have e : dS.pos (g b).1 - dS.pos (g r₁).1 = (dS.pos (g b).1 - dS.pos (g a).1) + (dS.pos (g a).1 - dS.pos (g r₁).1) := by abel
    have h1 : enorm4 (dS.pos (g b).1 - dS.pos (g a).1) ≤ el dS E g := by
      rcases hab with q | q
      · have := edge_le_el (dS := dS) q g
        rwa [YMFlow.Lib.Misc.enorm4_sub_comm] at this
      · exact edge_le_el (dS := dS) q g
    rw [e]
    refine (YMFlow.Lib.Taylor.enorm4_add_le _ _).trans ?_
    linarith [h g]

variable (N dS) in
/-- **A connected graph gives the decay in the distance of any two slots**, linearly in the amplitude. -/
theorem ed_dec [Fintype I] {E : List (I × I)} {r₁ : I} (hE : ∀ r, Reach E r₁ r) {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ K' : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ) (D : (I → S × LieIdx N) → T3), 0 ≤ A → Ed dS c K A E D →
      Dec dS c' K' (C * A) D := by
  classical
  choose M hM0 hM using fun r => reach_dist (N := N) (dS := dS) (hE r)
  set T := 2 * ∑ r, M r + 1 with hT
  have hs : 0 ≤ ∑ r, M r := Finset.sum_nonneg fun r _ => hM0 r
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hd : ∀ (g : I → S × LieIdx N) r r₀, enorm4 (dS.pos (g r).1 - dS.pos (g r₀).1) ≤ T * el dS E g := fun g r r₀ => by
    have e : dS.pos (g r).1 - dS.pos (g r₀).1 = (dS.pos (g r).1 - dS.pos (g r₁).1) + (dS.pos (g r₁).1 - dS.pos (g r₀).1) := by abel
    have h0 := el_nonneg (dS := dS) E g
    have h1 := (YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (g r).1 - dS.pos (g r₁).1) (dS.pos (g r₁).1 - dS.pos (g r₀).1))
    have h2 := hM r g
    have h3 := hM r₀ g
    rw [YMFlow.Lib.Misc.enorm4_sub_comm] at h3
    have h4 : M r ≤ ∑ r, M r := Finset.single_le_sum (fun r _ => hM0 r) (Finset.mem_univ r)
    have h5 : M r₀ ≤ ∑ r, M r := Finset.single_le_sum (fun r _ => hM0 r) (Finset.mem_univ r₀)
    rw [e]
    have h6 := mul_le_mul_of_nonneg_right h4 h0
    have h7 := mul_le_mul_of_nonneg_right h5 h0
    rw [hT]; nlinarith
  set n := Fintype.card I with hn
  obtain ⟨C, hC, hCe⟩ := YMFlow.Lib.Series.one_add_pow_le_exp (b := c / (2 * T)) (by positivity) (n * K)
  refine ⟨c / (2 * T), by positivity, n * K, C, hC, fun A D hA h g r₀ r => ?_⟩
  set L := el dS E g
  have hL : 0 ≤ L := el_nonneg E g
  have hp := enorm4_nonneg (dS.pos (g r₀).1)
  have hw : wg dS g ≤ ((1 + enorm4 (dS.pos (g r₀).1)) * (1 + T * L)) ^ n := by
    unfold wg
    refine (Finset.prod_le_prod (g := fun _ => (1 + enorm4 (dS.pos (g r₀).1)) * (1 + T * L)) (fun r _ => by
      have := enorm4_nonneg (dS.pos (g r).1); positivity) fun r _ => ?_).trans (le_of_eq (by rw [Finset.prod_const, Finset.card_univ]))
    have e : dS.pos (g r).1 = dS.pos (g r₀).1 + (dS.pos (g r).1 - dS.pos (g r₀).1) := by abel
    have h1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos (g r₀).1) (dS.pos (g r).1 - dS.pos (g r₀).1)
    rw [← e] at h1
    have h2 := hd g r r₀
    have h3 : 0 ≤ enorm4 (dS.pos (g r₀).1) * (T * L) := by positivity
    nlinarith
  refine (h g).trans ?_
  have h1 : wg dS g ^ K ≤ (1 + enorm4 (dS.pos (g r₀).1)) ^ (n * K) * (C * Real.exp (c / 2 * L)) := by
    refine (pow_le_pow_left₀ (by have := one_le_wg (dS := dS) g; positivity) hw K).trans ?_
    rw [← pow_mul, mul_pow]
    refine mul_le_mul_of_nonneg_left ((hCe _ (by positivity)).trans (le_of_eq ?_)) (by positivity)
    congr 2; field_simp
  have h2 : Real.exp (c / 2 * L) * Real.exp (-(c * L)) ≤ Real.exp (-(c / (2 * T) * enorm4 (dS.pos (g r).1 - dS.pos (g r₀).1))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left (hd g r r₀) (show 0 ≤ c / (2 * T) by positivity)
    have h4 : c / (2 * T) * (T * L) = c / 2 * L := by field_simp
    linarith
  calc A * wg dS g ^ K * Real.exp (-(c * L))
      ≤ A * ((1 + enorm4 (dS.pos (g r₀).1)) ^ (n * K) * (C * Real.exp (c / 2 * L))) * Real.exp (-(c * L)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA) (Real.exp_pos _).le
    _ = C * A * (1 + enorm4 (dS.pos (g r₀).1)) ^ (n * K) * (Real.exp (c / 2 * L) * Real.exp (-(c * L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## Vertices and kernels -/

end YMFlow.M3.Proofs.Ends
