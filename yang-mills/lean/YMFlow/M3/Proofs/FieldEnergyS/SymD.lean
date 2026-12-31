module

public import YMFlow.M3.Proofs.FieldEnergyS.SymE
public import YMFlow.M3.Proofs.FieldEnergyS.EndStep
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Misc.Misc19
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor17

/-!
# l.fieldenergy, Part B: gauge invariance of the second derivative of the density on one torus

A function `F` of the coarse field which is invariant under constant conjugations has `DF(0) = 0` (`fderiv_zero_of_ad`: `𝔰𝔲(N)` has
no invariant functional). If it is also invariant along `exp(tφ(x)) exp(tA) exp(-tφ(y))`, then `D²F(0)[∇φ, A] = 0`
(`second_grad`). Both for the density: `CSeq.eB_first`, `CSeq.eB_grad`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- The curve `log(exp(zu) exp(za) exp(zv)⁻¹)`. -/
theorem curve_gV (u a v : Lie N) :
    ContDiffAt ℝ 2 (fun z => logSU (YMFlow.Lib.Taylor.gV u a v z)) 0 ∧
    HasDerivAt (fun z => logSU (YMFlow.Lib.Taylor.gV u a v z)) (u + a - v) 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℝ), expSU (logSU (YMFlow.Lib.Taylor.gV u a v z)) = YMFlow.Lib.Taylor.gV u a v z := by
  obtain ⟨O, hOo, h1O, hO⟩ := YMFlow.Lib.Taylor.exists_good_nhd (N := N)
  have hP := YMFlow.Lib.Gaussian.contDiff_gV_mat u a v
  have h0 : ((YMFlow.Lib.Taylor.gV u a v 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [YMFlow.Lib.Taylor.gV_zero]; rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ContDiffAt.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) ?_ (by exact WithTop.coe_le_coe.2 le_top)
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N)
        ((YMFlow.Lib.Taylor.gV u a v 0 : SU N) : YMFlow.Lib.SUChart.Mat N) := by
      rw [h0]; exact (hO _ h1O).1
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z => logSeries ((YMFlow.Lib.Taylor.gV u a v z : SU N) : YMFlow.Lib.SUChart.Mat N)) 0 :=
      ContDiffAt.comp (g := (logSeries : YMFlow.Lib.SUChart.Mat N → YMFlow.Lib.SUChart.Mat N)) (0 : ℝ) h1 hP.contDiffAt
    exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp (0 : ℝ) h2
  · refine (YMFlow.Lib.SUChart.hasDerivAt_logSU (YMFlow.Lib.Gaussian.hasDerivAt_gV_mat u a v) h0).congr_deriv ?_
    exact YMFlow.Lib.SUChart.skewPart_mat (u + a - v)
  · filter_upwards [hP.continuous.continuousAt.eventually (hOo.mem_nhds (by beta_reduce; rw [h0]; exact h1O))] with z hz
    exact (hO _ hz).2 _

section One

variable {L : ℕ+} {F : Field (Torus L) (Lie N) → ℝ}

/-- `Ad_g` of every component. -/
def adF (g : SU N) (B : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) := fun e => adSU g (B e)

theorem adF_smul (g : SU N) (t : ℝ) (B : Field (Torus L) (Lie N)) : adF g (t • B) = t • adF g B :=
  funext fun e => YMFlow.Lib.SUChart.adSU_smul g t (B e)

theorem deriv_line (hF : ContDiffAt ℝ 2 F 0) (A : Field (Torus L) (Lie N)) :
    taylorCoeff 1 (fun t : ℝ => F (t • A)) = fderiv ℝ F 0 A := by
  rw [YMFlow.Lib.Critical.tc_comp_one hF (YMFlow.Lib.Critical.line_smooth A) (zero_smul ℝ A)]
  congr 1
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).deriv

/-- No invariant functional. -/
theorem fderiv_zero_of_ad (hF : ContDiffAt ℝ 2 F 0) (hinv : ∀ g : SU N, ∀ᶠ B in 𝓝 (0 : Field (Torus L) (Lie N)), F (adF g B) = F B) :
    fderiv ℝ F 0 = 0 := by
  have h1 : ∀ (g : SU N) (A : Field (Torus L) (Lie N)), fderiv ℝ F 0 (adF g A) = fderiv ℝ F 0 A := fun g A => by
    rw [← deriv_line hF, ← deriv_line hF]
    refine YMFlow.Lib.Misc.taylorCoeff_congr ?_ 1
    have hc : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by
      simpa using (YMFlow.Lib.Critical.line_smooth A).continuousAt.tendsto
    filter_upwards [hc.eventually (hinv g)] with t ht
    rw [← adF_smul]; exact ht
  have h2 : ∀ e : Link (Torus L), ((fderiv ℝ F 0).toLinearMap ∘ₗ LinearMap.single ℝ (fun _ : Link (Torus L) => Lie N) e) = 0 := by
    intro e
    refine YMFlow.Lib.Misc.invariant_functional _ fun V X => ?_
    show fderiv ℝ F 0 (Pi.single e (adSU V X)) = fderiv ℝ F 0 (Pi.single e X)
    rw [← h1 V (Pi.single e X)]
    congr 1
    funext e'
    unfold adF
    by_cases he : e' = e
    · subst he; simp
    · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he]
      exact (YMFlow.Lib.SUChart.adLIE V).map_zero.symm
  ext A
  rw [YMFlow.Lib.Critical.lin_expand]
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  have h3 : fderiv ℝ F 0 (atLink ℓ.1 (lieBasis N ℓ.2)) = 0 := by
    have := congrArg (fun T : Lie N →ₗ[ℝ] ℝ => T (lieBasis N ℓ.2)) (h2 ℓ.1)
    simpa [atLink] using this
  rw [h3, zero_mul]

/-- The path `log(exp(tφ(x)) exp(tA) exp(-tφ(y)))`. -/
def gPath (φ : Pt (Torus L) → Lie N) (A : Field (Torus L) (Lie N)) (t : ℝ) : Field (Torus L) (Lie N) :=
  fun e => logSU (YMFlow.Lib.Taylor.gV (φ e.1) (A e) (φ e.tgt) t)

theorem gPath_facts (φ : Pt (Torus L) → Lie N) (A : Field (Torus L) (Lie N)) :
    ContDiffAt ℝ 2 (gPath φ A) 0 ∧ gPath φ A 0 = 0 ∧ deriv (gPath φ A) 0 = A - grad φ ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), expField (gPath φ A t) = fun e => YMFlow.Lib.Taylor.gV (φ e.1) (A e) (φ e.tgt) t := by
  have h := fun e : Link (Torus L) => curve_gV (φ e.1) (A e) (φ e.tgt)
  refine ⟨contDiffAt_pi.2 fun e => (h e).1, ?_, ?_, ?_⟩
  · funext e
    unfold gPath
    rw [YMFlow.Lib.Taylor.gV_zero, YMFlow.Lib.SUChart.logSU_one]; rfl
  · refine (hasDerivAt_pi.2 fun e => ?_).deriv
    refine (h e).2.1.congr_deriv ?_
    simp only [Pi.sub_apply, grad]; abel
  · filter_upwards [eventually_all.2 fun e => (h e).2.2] with t ht
    exact funext ht

/-- **The second derivative vanishes on gradients.** -/
theorem second_grad (hF : ContDiffAt ℝ 2 F 0) (h0 : fderiv ℝ F 0 = 0) (φ : Pt (Torus L) → Lie N)
    (hinv : ∀ A : Field (Torus L) (Lie N), ∀ᶠ t in 𝓝 (0 : ℝ), F (gPath φ A t) = F (t • A)) (A : Field (Torus L) (Lie N)) :
    fderiv ℝ (fderiv ℝ F) 0 (grad φ) A = 0 := by
  set Q := fderiv ℝ (fderiv ℝ F) 0
  have hs : ∀ u v, Q u v = Q v u := fun u v => (hF.isSymmSndFDerivAt (by simp)).eq u v
  have h1 : ∀ A, Q (A - grad φ) (A - grad φ) = Q A A := fun A => by
    obtain ⟨a1, a2, a3, -⟩ := gPath_facts φ A
    have e1 := YMFlow.Lib.Critical.tc_comp_two hF a1 a2
    have e2 := YMFlow.Lib.Critical.tc_comp_two hF (YMFlow.Lib.Critical.line_smooth A) (zero_smul ℝ A)
    have e3 := YMFlow.Lib.Misc.taylorCoeff_congr (hinv A) 2
    have e4 : deriv (fun t : ℝ => t • A) 0 = A := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).deriv
    rw [h0, a3] at e1
    rw [h0, e4] at e2
    simp only [_root_.zero_apply, zero_add] at e1 e2
    have e5 := e1.symm.trans (e3.trans e2)
    linarith
  have h2 := h1 0
  have h3 := h1 A
  simp only [map_sub, map_zero, map_neg, _root_.neg_apply, _root_.sub_apply, zero_sub, neg_neg] at h2 h3
  have h4 := hs A (grad φ)
  linarith

end One

/-! ## The density -/

variable {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {r r' : ℝ} {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)}
  {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}
  (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (W1 W2 : LocalAction N c₀ Cj)
  (H : HaarChart N)
include h g

/-- `D E(0) = 0`. -/
theorem CSeq.eB_first (hu : YMFlow.Lib.Critical.Uniq K W0 r r' UT) (m : ℕ) (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) :
    fderiv ℝ (eB K W0 W1 W2 H G UT m χ) 0 = 0 := by
  refine fderiv_zero_of_ad ((CSeq.eB_smooth (h := h)) g W1 W2 H m χ) fun V => ?_
  filter_upwards [(CSeq.good_ev (h := h)) g W1 W2 H m] with B hB
  have hw : expField (adF V B) = gaugeAct (fun _ => V) (expField B) :=
    funext fun e => YMFlow.Lib.SUChart.expSU_adSU V (B e)
  refine CSeq.eB_gauge (h := h) (g := g) hu hB (fun f => ?_) (fun _ => V) hw (fun e => ?_) χ
  · rw [hw]
    exact (YMFlow.Lib.Resolvent.absSU_conj _ V).le.trans (hB.near f)
  · have h1 := hB.sz e
    have h2 := h.r0
    exact (YMFlow.Lib.Resolvent.absSU_conj _ V).le.trans (by linarith)

/-- `D²E(0)[∇φ, A] = 0`. -/
theorem CSeq.eB_grad (hu : YMFlow.Lib.Critical.Uniq K W0 r r' UT) (m : ℕ) (χ : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)) → Prop) (φ : Pt (Torus (Lc m)) → Lie N)
    (A : Field (Torus (Lc m)) (Lie N)) : fderiv ℝ (fderiv ℝ (eB K W0 W1 W2 H G UT m χ)) 0 (grad φ) A = 0 := by
  have hN := YMFlow.Lib.Critical.hN1 K
  have hr := h.r0
  refine second_grad ((CSeq.eB_smooth (h := h)) g W1 W2 H m χ) ((CSeq.eB_first (h := h)) g W1 W2 H hu m χ) φ (fun A => ?_) A
  obtain ⟨a1, a2, -, a4⟩ := gPath_facts φ A
  have c1 : Tendsto (gPath φ A) (𝓝 0) (𝓝 0) := by simpa only [a2] using a1.continuousAt.tendsto
  have c2 : Tendsto (fun t : ℝ => t • A) (𝓝 0) (𝓝 0) := by simpa using (YMFlow.Lib.Critical.line_smooth A).continuousAt.tendsto
  have c3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, absSU (expSU (t • φ x)) < r / 4 := eventually_all.2 fun x => by
    have h1 : Continuous fun t : ℝ => absSU (expSU (t • φ x)) :=
      YMFlow.Lib.Misc.continuous_absSU.comp (YMFlow.Lib.SUChart.continuous_expSU.comp (by fun_prop))
    refine h1.continuousAt.eventually (gt_mem_nhds ?_)
    beta_reduce
    rw [zero_smul, YMFlow.Lib.SUChart.expSU_zero', YMFlow.Lib.Critical.absSU_one hN]
    positivity
  filter_upwards [a4, c1.eventually (h.near_B m), c2.eventually ((CSeq.good_ev (h := h)) g W1 W2 H m), c3] with t t1 t2 t3 t4
  refine CSeq.eB_gauge (h := h) (g := g) hu t3 t2 (fun x => expSU (t • φ x)) ?_ (fun e => ?_) χ
  · rw [t1]; rfl
  · set w := fun x => expSU (t • φ x)
    have h1 := t3.sz e
    have h2 := (YMFlow.Lib.Resolvent.absSU_mul hN (w (M2.cellT K.b (Lc m) e.1) * UT m (expField (t • A)) e)
      (w (M2.cellT K.b (Lc m) e.tgt))⁻¹)
    have h3 := YMFlow.Lib.Resolvent.absSU_mul hN (w (M2.cellT K.b (Lc m) e.1)) (UT m (expField (t • A)) e)
    rw [YMFlow.Lib.Resolvent.absSU_inv] at h2
    have h4 := t4 (M2.cellT K.b (Lc m) e.1)
    have h5 := t4 (M2.cellT K.b (Lc m) e.tgt)
    show absSU (w (M2.cellT K.b (Lc m) e.1) * UT m (expField (t • A)) e * (w (M2.cellT K.b (Lc m) e.tgt))⁻¹) ≤ r
    linarith

end YMFlow.M3.Proofs.FieldEnergyS
