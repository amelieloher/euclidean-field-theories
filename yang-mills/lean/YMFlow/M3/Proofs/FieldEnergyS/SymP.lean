module

public import YMFlow.M3.Proofs.FieldEnergyS.SymG
public import YMFlow.M3.Proofs.FieldEnergyS.SymT
public import YMFlow.Lib.SUChart.RJ1

/-!
# l.fieldenergy, Part B: the symmetries of the vertex functions and of the critical points

`Φ(g̃U, gV) = Φ(U, V)` for fields with small plaquettes (`torusPhi_gauge`), the critical points (`critical_gauge`), and the
data `Cov` for the translations (`cov_translate`) and for the gauge transformations (`cov_gauge`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc Lf : ℕ+}

theorem onX_gauge (W : LocalTerms N c Cj) (χ : Pt (Torus Lf) → Prop) (g : Gauge (Torus Lf) N) (U : Field (Torus Lf) (SU N)) :
    YMFlow.Lib.Critical.onX W χ (gaugeAct g U) = YMFlow.Lib.Critical.onX W χ U := by
  unfold YMFlow.Lib.Critical.onX
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∀ S, YMFlow.Lib.Torus.tTerm W.a Lf x S (gaugeAct g U) = YMFlow.Lib.Torus.tTerm W.a Lf x S U := fun S => by
    unfold YMFlow.Lib.Torus.tTerm
    rw [YMFlow.Lib.Torus.periodic_gaugeAct, YMFlow.Lib.Misc.translate_gaugeAct, W.gauge S]
  simp only [h1]

theorem qLocal_gauge (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (g : Gauge (Torus Lf) N) {U : Field (Torus Lf) (SU N)}
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (f : Link (Torus Lc)) :
    K.qLocal (gaugeAct g U) f = g (coarsePt hL f.1) * K.qLocal U f * (g (coarsePt hL f.tgt))⁻¹ := by
  have hG : ∀ p, absSU (hol (gaugeAct g U) p) ≤ K.δ₀ := fun p => by
    rw [YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Resolvent.absSU_conj]; exact hU p
  have fU : ∀ ω, K.Q hL U ω f = K.qLocal U f := fun ω => K.Q_flat hL _ ω f fun p _ => hU p
  have fG : ∀ ω, K.Q hL (gaugeAct g U) ω f = K.qLocal (gaugeAct g U) f := fun ω => K.Q_flat hL _ ω f fun p _ => hG p
  have key := YMFlow.Lib.Misc.Q_gauge_pointwise K hL g U f (fun ω ω' => by rw [fU, fU]) (fun ω ω' => by rw [fG, fG]) (fun _ => 0)
  rwa [fG, fU] at key

/-- **`Φ(g̃U, gV) = Φ(U, V)`.** -/
theorem torusPhi_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) (hL : (Lf : ℕ) = K.b * Lc) {gf : Gauge (Torus Lf) N}
    {g : Gauge (Torus Lc) N} (hg : ∀ y, gf (coarsePt hL y) = g y) {U : Field (Torus Lf) (SU N)}
    (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (V : Field (Torus Lc) (SU N)) :
    torusPhi K W0 (gaugeAct gf U) (gaugeAct g V) = torusPhi K W0 U V := by
  unfold torusPhi
  rw [YMFlow.Lib.Critical.onTorus_gaugeAct]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [qLocal_gauge K hL gf hU, hg, hg, ← YMFlow.Lib.SUChart.rho_conj (V f * (K.qLocal U f)⁻¹) (g f.1)]
  congr 1
  simp only [gaugeAct]
  group

/-- The plaquettes of `exp(A)U` stay small. -/
theorem near_plaq {δ : ℝ} {U : Field (Torus Lf) (SU N)} (hU : ∀ p, absSU (hol U p) < δ) :
    ∀ᶠ A in 𝓝 (0 : Field (Torus Lf) (Lie N)), ∀ p, absSU (hol (expMul A U) p) ≤ δ := by
  refine eventually_all.2 fun p => ?_
  have hc : Continuous fun A : Field (Torus Lf) (Lie N) => absSU (hol (expMul A U) p) := by
    refine YMFlow.Lib.Misc.continuous_absSU.comp ?_
    have h1 : ∀ e, Continuous fun A : Field (Torus Lf) (Lie N) => expMul A U e := fun e =>
      (YMFlow.Lib.SUChart.continuous_expSU.comp (continuous_apply e)).mul continuous_const
    unfold hol
    exact (((h1 _).mul (h1 _)).mul (h1 _).inv).mul (h1 _).inv
  have h0 : absSU (hol (expMul (0 : Field (Torus Lf) (Lie N)) U) p) < δ := by rw [expMul_zero']; exact hU p
  exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun A hA => le_of_lt hA

/-- A gauge transformation which is constant on the two ends of the links of the tree. -/
def TreeConst (b : ℕ) (gf : Gauge (Torus Lf) N) : Prop := ∀ e : Link (Torus Lf), inTreeT b e → gf e.1 = gf e.tgt

/-- **The critical points under the gauge transformations.** -/
theorem critical_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) (hL : (Lf : ℕ) = K.b * Lc) {gf : Gauge (Torus Lf) N}
    {g : Gauge (Torus Lc) N} (hg : ∀ y, gf (coarsePt hL y) = g y) (ht : TreeConst K.b gf) {r : ℝ}
    {U : Field (Torus Lf) (SU N)} (hU : ∀ p, absSU (hol U p) < K.δ₀) {V : Field (Torus Lc) (SU N)}
    (h : IsCriticalT K W0 r V U) (hr : ∀ e, absSU (gaugeAct gf U e) ≤ r) :
    IsCriticalT K W0 r (gaugeAct g V) (gaugeAct gf U) := by
  refine ⟨hL, ⟨fun e he => ?_, fun e _ => hr e⟩, fun e he X => ?_⟩
  · unfold gaugeAct
    rw [h.2.1.1 e he, ht e he, mul_one, mul_inv_cancel]
  · refine (h.2.2 e he (adSU (gf e.1)⁻¹ X)).congr_of_eventuallyEq ?_
    have hc : Tendsto (fun s : ℝ => s • atLink e (adSU (gf e.1)⁻¹ X)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => s • (atLink e (adSU (gf e.1)⁻¹ X) : Field (Torus Lf) (Lie N)) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually (near_plaq hU)] with s hs
    refine Eq.trans ?_ (torusPhi_gauge K W0 hL hg hs V)
    congr 1
    rw [expMul_gauge K.b]
    congr 2
    funext f
    rw [gSym_σ]
    simp only [Pi.smul_apply]
    rw [YMFlow.Lib.SUChart.adSU_smul]
    congr 1
    unfold atLink
    by_cases hf : f = e
    · subst hf; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hf, Pi.single_eq_of_ne hf, YMFlow.Lib.SUChart.adSU_zero]

section Covs

variable {K : Construction N ε} {W0 W1 W2 : LocalAction N c Cj} {H : HaarChart N} {TT : Type}
  {tg : GaugeTarget (Torus Lf) N TT} {G : GaugeKernels (Torus Lf) N TT} {δ a : ℝ} {C : ℕ → ℝ}

/-- **The translations.** -/
theorem cov_translate (hL : (Lf : ℕ) = K.b * Lc) (y : Pt (Torus Lc)) {U : Field (Torus Lf) (SU N)}
    (hG : IsGaugeCondOn (InCoarseT K.b (L := Lf)) tg δ a C G) (hU : ∀ p, absSU (hol U p) ≤ δ)
    (htg : ∀ τ, tg.comp (tg.shift (coarsePt hL y) τ) ↔ tg.comp τ) (V : Field (Torus Lc) (SU N))
    (χ : Pt (Torus Lf) → Prop) :
    Cov K (tSym N hL y) W0 W1 W2 H V (translate y V) U (translate (coarsePt hL y) U) tg G χ
      fun x => χ (x + coarsePt hL y) where
  phi := Eventually.of_forall fun A => by beta_reduce; rw [expMul_translate, torusPhi_translate]
  w1 A := by rw [expMul_translate, onTorus_translate]
  w2 A := by rw [expMul_translate, onTorus_translate]
  logh := Eventually.of_forall fun A => by
    beta_reduce
    exact (Fintype.sum_equiv (shL (coarsePt hL y)) _ (fun e => logUpsilonNeg H ((tSym N hL y).σ A e)) fun e => by rw [tSym_σ])
  g := gcov_translate hL y hG hU htg
  on2 := onX_translate _ _ _ _
  chi i j h := by
    have h1 : j.1.1 = i.1.1 + coarsePt hL y := congrArg (fun k : FLabT Lf N => k.1.1) (pMat_ne _ h)
    rw [h1]

theorem logUps_ad (H : HaarChart N) (g : SU N) : ∀ᶠ X in 𝓝 (0 : Lie N), logUpsilonNeg H (adSU g X) = logUpsilonNeg H X := by
  filter_upwards [Metric.ball_mem_nhds (0 : Lie N) H.r_pos] with X hX
  unfold logUpsilonNeg
  rw [YMFlow.Lib.Ward.J_ad H g hX]

/-- **The gauge transformations.** -/
theorem cov_gauge (hL : (Lf : ℕ) = K.b * Lc) {gf : Gauge (Torus Lf) N} {g : Gauge (Torus Lc) N}
    (hg : ∀ y, gf (coarsePt hL y) = g y) {U : Field (Torus Lf) (SU N)}
    (hG : IsGaugeCondOn (InCoarseT K.b (L := Lf)) tg δ a C G) (hU : ∀ p, absSU (hol U p) ≤ δ)
    (hU' : ∀ p, absSU (hol U p) < K.δ₀) (V : Field (Torus Lc) (SU N)) (χ : Pt (Torus Lf) → Prop) :
    Cov K (gSym K.b gf) W0 W1 W2 H V (gaugeAct g V) U (gaugeAct gf U) tg G χ χ where
  phi := by
    have hc : Tendsto (gSym K.b gf).σ (𝓝 0) (𝓝 0) := by simpa using (gSym K.b gf).σ.continuous.tendsto 0
    filter_upwards [hc.eventually (near_plaq hU')] with A hA
    rw [expMul_gauge K.b, torusPhi_gauge K W0 hL hg hA]
  w1 A := by rw [expMul_gauge K.b, YMFlow.Lib.Critical.onTorus_gaugeAct]
  w2 A := by rw [expMul_gauge K.b, YMFlow.Lib.Critical.onTorus_gaugeAct]
  logh := by
    have h1 : ∀ᶠ A in 𝓝 (0 : Field (Torus Lf) (Lie N)), ∀ e, logUpsilonNeg H (adSU (gf e.1)⁻¹ (A e)) = logUpsilonNeg H (A e) :=
      eventually_all.2 fun e => (continuous_apply e).tendsto (0 : Field (Torus Lf) (Lie N)) |>.eventually (logUps_ad H _)
    filter_upwards [h1] with A hA
    exact Finset.sum_congr rfl fun e _ => (hA e).symm
  g := gcov_gauge gf hG hU
  on2 := onX_gauge _ _ _ _
  chi i j h := by
    have h1 : i.1 = j.1 := rMat_ne (g := fun e : Link (Torus Lf) => gf e.1) h
    rw [h1]

end Covs

end YMFlow.M3.Proofs.FieldEnergyS
