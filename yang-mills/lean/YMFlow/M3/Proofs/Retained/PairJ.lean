module

public import YMFlow.M3.Proofs.Retained.LocJ
public import YMFlow.M3.Proofs.Retained.Reduce
public import YMFlow.Lib.Ward.PK4
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# x.retained, stage B10: the pair `(𝒢∘, 𝒟∘⁺)` of the joint space

`JB`: a bundle whose vertices are those of the joint space. The kernels with exponential decay are local (`ll_of_line`); with `𝒦𝒟 = 0` and
the properties of `𝒢∘`, `(𝒟∘*𝒟∘)⁻¹` the blocks `𝒢∘`, `𝒟∘⁺` are a pair (`lpJ`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {ε : ℝ}

/-! ## Decay -/

theorem pow_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 ≤ d → (1 + d) ^ k * Real.exp (-(c * d)) ≤ C := by
  refine ⟨(k.factorial : ℝ) / c ^ k * Real.exp c, by positivity, fun d hd => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c * (1 + d)) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  have e : Real.exp (c * (1 + d)) = Real.exp c * Real.exp (c * d) := by rw [← Real.exp_add]; ring_nf
  rw [e] at h
  have h2 : (1 + d) ^ k ≤ (k.factorial : ℝ) / c ^ k * Real.exp c * Real.exp (c * d) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ (k.factorial : ℝ) / c ^ k * Real.exp c * Real.exp (c * d) * Real.exp (-(c * d)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **A line is a local kernel.** -/
theorem ll_of_line {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {A : S × LieIdx N → S' × LieIdx N → T3}
    (h : LineD (fun i : S × LieIdx N => dS.pos i.1) (fun j : S' × LieIdx N => dS'.pos j.1) A) : LL (wS dS) (wS dS') A := by
  obtain ⟨c, hc, C, hC, K, h⟩ := h
  refine ll_of_dist (m := K) fun k => ?_
  obtain ⟨E, hE, hk⟩ := pow_exp_le hc k
  refine ⟨C * E, mul_nonneg hC hE, fun p q => ?_⟩
  have h1 := h p q
  have h2 := hk _ (YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1 - dS'.pos q.1))
  have hp := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1)
  have hq := YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos q.1)
  have hd : 0 ≤ dd (dS.pos p.1) (dS'.pos q.1) ^ k := pow_nonneg (zero_le_one.trans (one_le_dd _ _)) k
  calc _ ≤ C * ((1 + enorm4 (dS.pos p.1)) ^ K * (1 + enorm4 (dS'.pos q.1)) ^ K) * Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1))) *
        dd (dS.pos p.1) (dS'.pos q.1) ^ k := mul_le_mul_of_nonneg_right h1 hd
    _ = C * ((1 + enorm4 (dS.pos p.1)) ^ K * (1 + enorm4 (dS'.pos q.1)) ^ K) *
        ((1 + enorm4 (dS.pos p.1 - dS'.pos q.1)) ^ k * Real.exp (-(c * enorm4 (dS.pos p.1 - dS'.pos q.1)))) := by unfold dd; ring
    _ ≤ C * ((1 + enorm4 (dS.pos p.1)) ^ K * (1 + enorm4 (dS'.pos q.1)) ^ K) * E := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by unfold wS; rw [mul_pow]; ring

theorem ll_mono {α β : Type} {w : α → ℝ} {v : β → ℝ} (hw : IsWt w) (hv : IsWt v) {A B : α → β → T3} (h : LL w v A)
    (e : ∀ a b, n3 (B a b) ≤ n3 (A a b)) : LL w v B :=
  ⟨fun K => by
    obtain ⟨m, C, hC, h1⟩ := h.1 K
    exact ⟨m, C, hC, fun a b => (mul_le_mul_of_nonneg_right (e a b) (hv.pow_pos b K).le).trans (h1 a b)⟩, fun K => by
    obtain ⟨m, C, hC, h1⟩ := h.2 K
    exact ⟨m, C, hC, fun b a => (mul_le_mul_of_nonneg_right (e a b) (hw.pow_pos a K).le).trans (h1 b a)⟩⟩

/-- The product of two local kernels. -/
theorem mul_ll {S S' S'' : Type} {dS : SiteData S} {dS' : SiteData S'} {dS'' : SiteData S''} (h1 : IsWt (wS (N := N) dS))
    (h2 : IsWt (wS (N := N) dS')) (h3 : IsWt (wS (N := N) dS'')) {A : TKer N S S'} {B : TKer N S' S''} (hA : LL (wS dS) (wS dS') (tl A.lab))
    (hB : LL (wS dS') (wS dS'') (tl B.lab)) : tl (A.mul B).lab = mm (tl A.lab) (tl B.lab) ∧ LL (wS dS) (wS dS'') (tl (A.mul B).lab) := by
  have e : tl (A.mul B).lab = mm (tl A.lab) (tl B.lab) := NN.mul_lab fun p q => nn_gg_ll h1 h2 h3 (hA.gg h1 h2) hB p q
  exact ⟨e, by rw [e]; exact hA.mm_ll h1 h2 h3 hB⟩

/-! ## The bundle of the joint space -/

variable (K : Construction N ε) {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (W1 : LocalAction N c₁ Cj₁) (H : HaarChart N)
  (X : Lie N)

/-- The bundle of the vertices of the joint space. -/
def vJS : VD (JLab N) (GLab N) :=
  VD.ofS (jointSpace K W0 X W1 H) (wS (jointLinkSites K.b)) (wS (finePtSites K.b)) (fun φ => sJ K.b φ.1 ×ˢ Finset.univ) cCC

/-- What is used of the bundle. -/
structure JB : Prop where
  loc : Loc (vJS K W0 W1 H X) fl (inn K.b)
  kd : ∀ i φ, mm (vJS K W0 W1 H X).K (vJS K W0 W1 H X).D i φ = 0

/-- The bundle from a space of fields. -/
theorem jb_of_fsp {h : JLink → ℝ → Lie N → ℝ} {Φ W : List (JLab N) → ℝ → ℝ} (s : FSp X (jointLinkSites K.b) (finePtSites K.b) (sJ K.b) (vJ K.b X) h Φ W)
    {C0 : Type} [Finite C0] {c0 : C0 → JLink} (hcel : Cel (jointLinkSites K.b) c0)
    (e : vJS K W0 W1 H X = mkVD (wS (jointLinkSites K.b)) (wS (finePtSites K.b)) (sJ K.b) (vJ K.b X) h Φ W) : JB K W0 W1 H X :=
  ⟨by rw [e]; exact loc_of_fsp s hcel, by rw [e]; exact KD s hcel⟩

theorem coP_iff (b : ℕ) (x : Pt ℤ) : CoP b x ↔ InCoarseZ b x :=
  ⟨fun h k => Dvd.intro _ (congrFun h k), fun h => funext fun k => Int.mul_ediv_cancel' (h k)⟩

end YMFlow.M3.Proofs.Retained
