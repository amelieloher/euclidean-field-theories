module

public import YMFlow.M3.Proofs.Retained.YzL
public import YMFlow.Lib.Graphs.RAA3
public import YMFlow.Lib.Series.Series02

/-!
# x.retained, stage L1: the limits are in the weight classes

A limit of vectors on the tori which decay exponentially decays faster than every power of the weight of the joint labels (`VecL.vd`). The sums of
a vertex with `d` labels against `d` decaying vectors converge absolutely, for the limits of vertices on the tori (`VL.sm`) and for vertices of
polynomial growth (`sm_poly`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

/-! ## Weights and exponentials -/

theorem exp_pow {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 ≤ n → Real.exp (-(ε * n)) * (2 + 4 * n) ^ K ≤ C := by
  have hδ : 0 < ε / 4 := by positivity
  refine ⟨K.factorial / (ε / 4) ^ K * Real.exp (2 * (ε / 4)), by positivity, fun n hn => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (ε / 4 * (2 + 4 * n)) (by positivity) K
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 : (2 + 4 * n) ^ K ≤ Real.exp (ε / 4 * (2 + 4 * n)) * K.factorial / (ε / 4) ^ K := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact h1
  calc _ ≤ Real.exp (-(ε * n)) * (Real.exp (ε / 4 * (2 + 4 * n)) * K.factorial / (ε / 4) ^ K) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = K.factorial / (ε / 4) ^ K * (Real.exp (-(ε * n)) * Real.exp (ε / 4 * (2 + 4 * n))) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem midpt_le (e : Link ℤ) : enorm4 (midpt e) ≤ 1 + 4 * (pdist e.1 0 : ℝ) := by
  have h0 : ptR (0 : Pt ℤ) = 0 := funext fun i => Int.cast_zero
  have h1 := YMFlow.Lib.Misc.enorm4_le_add (midpt e) (ptR e.1)
  have h2 : enorm4 (midpt e - ptR e.1) ≤ 1 := YMFlow.Lib.Graphs.link_near e
  have h3 := YMFlow.Lib.Graphs.enorm4_ptR_sub e.1 0
  rw [h0, sub_zero] at h3
  linarith

variable {N : ℕ}

/-- The weight of a joint label and its point. -/
theorem wS_joint_le {b : ℕ} (hb : 0 < b) (i : JLab N) : wS (jointLinkSites b) i ≤ 2 + 4 * (pdist (jPos b i) 0 : ℝ) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨e | f, α⟩ := i
  · show 1 + enorm4 ((b : ℝ)⁻¹ • midpt e) ≤ 2 + 4 * (pdist e.1 0 : ℝ)
    rw [YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    have h1 := midpt_le e
    have h2 := mul_le_of_le_one_left (YMFlow.Lib.Misc.enorm4_nonneg (midpt e)) (inv_le_one_of_one_le₀ hb')
    linarith
  · show 1 + enorm4 (midpt f) ≤ 2 + 4 * (pdist (coarseZ b f.1) 0 : ℝ)
    have h1 := midpt_le f
    have h2 : (pdist f.1 0 : ℝ) ≤ pdist (coarseZ b f.1) 0 := by
      rw [pdist_coarseZ0 b f.1 hb]; exact_mod_cast Nat.le_mul_of_pos_left _ hb
    linarith

/-! ## The limits of vectors -/

section Dec

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} {S : Sys L I J}

theorem VecL.dec {x : ∀ m, J m → T3} {x' : I → T3} (h : VecL S x x') :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, n3 (x' i) ≤ C * Real.exp (-(ε * (pdist (S.pos i) 0 : ℝ))) := by
  obtain ⟨ε, hε, C, hC, h1⟩ := h.bd
  refine ⟨ε, hε, C, hC, fun i => n3_lim (h.lim i) ?_⟩
  filter_upwards [h1, S.lf_ev i] with m h1 h2
  have h3 := h1 (S.pr m i)
  rwa [← S.nT_lf, h2] at h3

/-- The absolute convergence of sums over `d` labels. -/
theorem sm_fin {d : ℕ} {g : Fin d → I → ℝ} (hg : ∀ r, Summable (g r)) (h0 : ∀ r i, 0 ≤ g r i) {C : ℝ} {F : (Fin d → I) → T3}
    (h : ∀ i, n3 (F i) ≤ C * ∏ r, g r (i r)) : Sm F :=
  Summable.of_nonneg_of_le (fun _ => n3_nonneg _) h ((YMFlow.Lib.Series.summable_pi_prod_dep d (fun _ => I) g hg h0).mul_left C)

theorem n3_prod {ι : Type} (s : Finset ι) (f : ι → T3) : n3 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, n3 (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    unfold n3
    simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (n3_nonneg _))

end Dec

/-- **A vertex of polynomial growth against decaying vectors.** -/
theorem sm_poly {I : Type} {w : I → ℝ} (hw : IsWt w) {d : ℕ} {Φ : (Fin d → I) → T3} {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ i, n3 (Φ i) ≤ C * ∏ r, w (i r) ^ m) {x : Fin d → I → T3} (hx : ∀ r, Vd w (x r)) : Sm fun i => Φ i * ∏ r, x r (i r) := by
  choose D hD h1 using fun r => hx r (m + 6)
  refine sm_fin (g := fun r i => D r * (w i ^ 6)⁻¹) (fun r => hw.summ.mul_left _)
    (fun r i => mul_nonneg (hD r) (inv_pos.2 (hw.pow_pos i 6)).le) (C := C) fun i => ?_
  have h2 : ∀ r, n3 (x r (i r)) ≤ D r * (w (i r) ^ (m + 6))⁻¹ := fun r => by
    rw [← div_eq_mul_inv, le_div_iff₀ (hw.pow_pos _ _)]; exact h1 r _
  have p0 : 0 ≤ ∏ r, w (i r) ^ m := Finset.prod_nonneg fun r _ => (hw.pow_pos _ _).le
  calc _ ≤ n3 (Φ i) * ∏ r, n3 (x r (i r)) := (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left (n3_prod _ _) (n3_nonneg _))
    _ ≤ (C * ∏ r, w (i r) ^ m) * ∏ r, D r * (w (i r) ^ (m + 6))⁻¹ :=
        mul_le_mul (hΦ i) (Finset.prod_le_prod (fun r _ => n3_nonneg _) fun r _ => h2 r) (Finset.prod_nonneg fun _ _ => n3_nonneg _)
          (mul_nonneg hC p0)
    _ = C * ∏ r, D r * (w (i r) ^ 6)⁻¹ := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        have p1 := (hw.pow_pos (i r) m).ne'
        have p2 := (hw.pow_pos (i r) 6).ne'
        rw [pow_add]; field_simp

variable {ε : ℝ} {K : Construction N ε} {Lc : ℕ → ℕ+} {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop}

/-- **A limit of decaying vectors decays faster than every power.** -/
theorem VecL.vd {x : ∀ m, JT K (Lc m) → T3} {x' : JLab N → T3} (h : VecL (jSys K hL) x x') : Vd (wS (jointLinkSites K.b)) x' := fun k => by
  obtain ⟨ε, hε, C, hC, h1⟩ := h.dec
  obtain ⟨D, hD, h2⟩ := exp_pow hε k
  refine ⟨C * D, mul_nonneg hC hD, fun i => ?_⟩
  have p : 0 ≤ wS (jointLinkSites K.b) i := zero_le_one.trans (wS_one_le _ i)
  have h3 := pow_le_pow_left₀ p (wS_joint_le (Lib.Misc.K_b_pos K) i) k
  calc n3 (x' i) * wS (jointLinkSites K.b) i ^ k ≤
        C * Real.exp (-(ε * (pdist (jPos K.b i) 0 : ℝ))) * (2 + 4 * (pdist (jPos K.b i) 0 : ℝ)) ^ k :=
        mul_le_mul (h1 i) h3 (pow_nonneg p k) (by positivity)
    _ = C * (Real.exp (-(ε * (pdist (jPos K.b i) 0 : ℝ))) * (2 + 4 * (pdist (jPos K.b i) 0 : ℝ)) ^ k) := mul_assoc _ _ _
    _ ≤ C * D := mul_le_mul_of_nonneg_left (h2 _ (Nat.cast_nonneg _)) hC

end YMFlow.M3.Proofs.Retained
