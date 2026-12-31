module

public import YMFlow.M2.Proofs.FixedField.P1.TInv
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Taylor.Taylor29

/-!
# l.fixedfield (i), helper: the Ward identity of the colour trace on a torus

`Z(s,t) = log(e^{sφ} e^{tA} e^{-sφ})` (link by link) is smooth, `exp Z(s,t) = γ_s exp(tA)` and `Z(0,t) = tA` near
`0`, `∂_s Z(0,0) = -∇φ`. With `G = t ∘ exp` gauge invariant (`TorOK.tTor_gauge`) and `DG(0) = 0`,
`∂_t ∂_s G(Z(s,t)) = D²G(0)[A, -∇φ] = 0` (`TorOK.ward`).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow.M2 YMFlow.Lib.SUChart

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `Z(s,t)_e = log(e^{sφ(x)} e^{tA_e} e^{-sφ(x+e_i)})`. -/
def Zg {Lc : ℕ+} (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) (p : ℝ × ℝ) :
    Field (Torus Lc) (Lie N) := fun e =>
  lg N (mat (expSU (p.1 • φ e.1) * expSU (p.2 • A e) * (expSU (p.1 • φ e.tgt))⁻¹))

variable {Lc : ℕ+}

theorem Zg_mat (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) (e : Link (Torus Lc)) :
    (fun p : ℝ × ℝ => mat (expSU (p.1 • φ e.1) * expSU (p.2 • A e) * (expSU (p.1 • φ e.tgt))⁻¹)) =
      fun p => NormedSpace.exp (iota N (p.1 • φ e.1)) * NormedSpace.exp (iota N (p.2 • A e)) *
        NormedSpace.exp (iota N (-(p.1 • φ e.tgt))) := by
  funext p
  rw [← expSU_neg]
  rfl

theorem Zg_mat_zero (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) (e : Link (Torus Lc)) :
    mat (expSU ((0 : ℝ × ℝ).1 • φ e.1) * expSU ((0 : ℝ × ℝ).2 • A e) * (expSU ((0 : ℝ × ℝ).1 • φ e.tgt))⁻¹) =
      1 := by
  simp [expSU_zero']

theorem contDiffAt_Zg (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) :
    ContDiffAt ℝ 2 (Zg φ A) 0 := by
  refine contDiffAt_pi.2 fun e => ?_
  have hM : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      mat (expSU (p.1 • φ e.1) * expSU (p.2 • A e) * (expSU (p.1 • φ e.tgt))⁻¹)) := by
    rw [Zg_mat]
    refine ((contDiff_exp_mat.comp ((iota N).contDiff.comp (contDiff_fst.smul contDiff_const))).mul
      (contDiff_exp_mat.comp ((iota N).contDiff.comp (contDiff_snd.smul contDiff_const)))).mul
      (contDiff_exp_mat.comp ((iota N).contDiff.comp (contDiff_fst.smul contDiff_const).neg))
  have hl : ContDiffAt ℝ 2 (lg N) (mat (expSU ((0 : ℝ × ℝ).1 • φ e.1) * expSU ((0 : ℝ × ℝ).2 • A e) *
      (expSU ((0 : ℝ × ℝ).1 • φ e.tgt))⁻¹)) := by
    rw [Zg_mat_zero]; exact contDiffAt_lg.of_le (WithTop.coe_le_coe.2 le_top)
  exact hl.comp (0 : ℝ × ℝ) hM.contDiffAt

theorem tendsto_Zg_mat (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) (e : Link (Torus Lc)) :
    Tendsto (fun p : ℝ × ℝ => mat (expSU (p.1 • φ e.1) * expSU (p.2 • A e) * (expSU (p.1 • φ e.tgt))⁻¹))
      (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      mat (expSU (p.1 • φ e.1) * expSU (p.2 • A e) * (expSU (p.1 • φ e.tgt))⁻¹)) := by
    rw [Zg_mat]
    exact ((contDiff_exp_mat (n := 0)).continuous.comp ((iota N).continuous.comp
      (continuous_fst.smul continuous_const))).mul ((contDiff_exp_mat (n := 0)).continuous.comp
      ((iota N).continuous.comp (continuous_snd.smul continuous_const)))
      |>.mul ((contDiff_exp_mat (n := 0)).continuous.comp ((iota N).continuous.comp
        (continuous_fst.smul continuous_const).neg))
  have := hc.tendsto 0
  rwa [Zg_mat_zero] at this

/-- `exp Z(s,t) = γ_s exp(tA)` near `0`. -/
theorem expField_Zg (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, expField (Zg φ A p) =
      gaugeAct (fun x => expSU (p.1 • φ x)) (expField (p.2 • A)) := by
  have h : ∀ e : Link (Torus Lc), ∀ᶠ p : ℝ × ℝ in 𝓝 0, expField (Zg φ A p) e =
      gaugeAct (fun x => expSU (p.1 • φ x)) (expField (p.2 • A)) e := by
    intro e
    filter_upwards [(tendsto_Zg_mat φ A e).eventually eventually_expSU_lg] with p hp
    simp only [expField, Zg, gaugeAct, Pi.smul_apply]
    rw [hp (expSU (p.1 • φ e.1) * expSU (p.2 • A e) * (expSU (p.1 • φ e.tgt))⁻¹).2]
  filter_upwards [Filter.eventually_all.2 h] with p hp
  funext e
  exact hp e

/-- `Z(0,t) = tA` near `0`. -/
theorem Zg_zero_left (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) :
    ∀ᶠ t : ℝ in 𝓝 0, Zg φ A (0, t) = t • A := by
  have h : ∀ e : Link (Torus Lc), ∀ᶠ t : ℝ in 𝓝 0, Zg φ A (0, t) e = t • A e := by
    intro e
    have ht : Tendsto (fun t : ℝ => t • A e) (𝓝 0) (𝓝 0) := by
      have := (tendsto_id.smul_const (A e) : Tendsto (fun t : ℝ => t • A e) (𝓝 0) (𝓝 ((0 : ℝ) • A e)))
      rwa [zero_smul] at this
    have hm : Tendsto (fun t : ℝ => mat (expSU (t • A e))) (𝓝 0) (𝓝 1) := by
      have := (tendsto_Zg_mat φ A e).comp
        ((Continuous.prodMk continuous_const continuous_id : Continuous fun t : ℝ => ((0 : ℝ), t)).tendsto' 0 0
          rfl)
      refine this.congr fun t => ?_
      simp [Function.comp, expSU_zero']
    filter_upwards [ht.eventually eventually_logSU_expSU, hm.eventually YMFlow.Lib.Taylor.logSU_eq_lg_near]
      with t h1 h2
    simp only [Zg, zero_smul, expSU_zero', one_mul, _root_.inv_one, mul_one]
    rw [← h2 _ rfl, h1]
  filter_upwards [Filter.eventually_all.2 h] with t ht
  funext e
  exact ht e

/-- `∂_s Z(s,0) = φ(x) - φ(x + e_i)` at `0`. -/
theorem hasDerivAt_Zg_left (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N))
    (hd : DifferentiableAt ℝ (Zg φ A) 0) :
    HasDerivAt (fun s : ℝ => Zg φ A (s, 0)) (fun e => φ e.1 - φ e.tgt) 0 := by
  have hc : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h0 : HasDerivAt (fun s => Zg φ A (s, 0)) (fderiv ℝ (Zg φ A) 0 (1, 0)) 0 := by
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc rfl
  convert h0 using 1
  funext e
  have he : HasDerivAt (fun s => Zg φ A (s, 0) e) (fderiv ℝ (Zg φ A) 0 (1, 0) e) 0 := (hasDerivAt_pi.1 h0) e
  have hz : Zg φ A ((0 : ℝ), (0 : ℝ)) e = 0 := by
    show lg N _ = 0
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, Zg_mat_zero]
    simp [lg, lmat_one]
  have hm1 : HasDerivAt (fun s => NormedSpace.exp (iota N (Zg φ A (s, 0) e)))
      (iota N (fderiv ℝ (Zg φ A) 0 (1, 0) e)) 0 := by
    have h1 : HasFDerivAt (NormedSpace.exp : Mat N → Mat N) (1 : Mat N →L[ℝ] Mat N)
        (iota N (Zg φ A ((0 : ℝ), (0 : ℝ)) e)) := by
      rw [hz, map_zero]; exact hasFDerivAt_exp_zero
    exact h1.comp_hasDerivAt (0 : ℝ) ((iota N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) he)
  have hm2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (φ e.1).mat) * NormedSpace.exp (s • (-φ e.tgt).mat))
      ((φ e.1).mat + (-φ e.tgt).mat) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (φ e.1).mat 0).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-φ e.tgt).mat 0)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at this
    exact this
  have hev : (fun s : ℝ => NormedSpace.exp (iota N (Zg φ A (s, 0) e))) =ᶠ[𝓝 0]
      fun s : ℝ => NormedSpace.exp (s • (φ e.1).mat) * NormedSpace.exp (s • (-φ e.tgt).mat) := by
    filter_upwards [((Continuous.prodMk continuous_id continuous_const : Continuous fun s : ℝ => (s, (0 : ℝ))).tendsto'
      0 0 rfl).eventually (expField_Zg φ A)] with s hs
    have h1 := congrArg mat (congrFun hs e)
    simp only [expField, gaugeAct, Pi.smul_apply, zero_smul, expSU_zero', mul_one] at h1
    rw [← expSU_neg] at h1
    rw [iota_apply]
    refine h1.trans ?_
    rw [← smul_neg]
    rfl
  have huniq := (hm2.congr_of_eventuallyEq hev).unique hm1
  rw [iota_apply] at huniq
  apply mat_injective
  rw [← huniq, sub_eq_add_neg]
  rfl

theorem neg_grad_eq (φ : Pt (Torus Lc) → Lie N) :
    (fun e : Link (Torus Lc) => φ e.1 - φ e.tgt) = -grad φ := by
  funext e
  simp only [grad, Link.tgt, Pi.neg_apply]
  abel

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {H : HaarChart N}
  {δ C r r' cH : ℝ}

/-- `G(Z(s,t)) = G(Z(0,t))` near `0`. -/
theorem TorOK.inv_Zg (h : TorOK K W Lc Ustar H δ C r r' cH) {S : Type} [Fintype S]
    (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N) (hr' : 0 < r') (φ : Pt (Torus Lc) → Lie N)
    (A : Field (Torus Lc) (Lie N)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, tTor K (W 0) Ustar l₀ (expField (Zg φ A p)) =
      tTor K (W 0) Ustar l₀ (expField (Zg φ A (0, p.2))) := by
  have hN := h.hN
  have hδ := h.hR.δ_pos
  have hr := h.hr
  set m := min (min (r' / 4) (r / 4)) δ
  have hm : 0 < m := lt_min (lt_min (by linarith) (by linarith)) hδ
  have hc1 : Continuous fun p : ℝ × ℝ => |p.1| * ‖φ‖ := continuous_fst.abs.mul continuous_const
  have hc2 : Continuous fun p : ℝ × ℝ => |p.2| * ‖A‖ := continuous_snd.abs.mul continuous_const
  have e1 := (hc1.tendsto 0).eventually (gt_mem_nhds (show (fun p : ℝ × ℝ => |p.1| * ‖φ‖) 0 < m by simpa using hm))
  have e2 := (hc2.tendsto 0).eventually (gt_mem_nhds (show (fun p : ℝ × ℝ => |p.2| * ‖A‖) 0 < m by simpa using hm))
  have e3 : ∀ᶠ p : ℝ × ℝ in 𝓝 0, Zg φ A (0, p.2) = p.2 • A :=
    (continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl).eventually (Zg_zero_left φ A)
  filter_upwards [expField_Zg φ A, e1, e2, e3] with p hp h1 h2 h3
  rw [hp, h3]
  have hσ : |p.2| * ‖A‖ ≤ r' := by linarith [min_le_left (min (r' / 4) (r / 4)) δ, min_le_left (r' / 4) (r / 4)]
  have hσδ : |p.2| * ‖A‖ ≤ 2 * δ := by linarith [min_le_right (min (r' / 4) (r / 4)) δ]
  have hγ : ∀ x, absSU (expSU (p.1 • φ x)) ≤ m := fun x => by
    refine (absSU_expSU_le hN _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm φ x) (abs_nonneg _)).trans h1.le
  have hV : ∀ f, absSU (S1.Vs A p.2 f) ≤ m := fun f => by
    refine (absSU_expSU_le hN _).trans ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm A f) (abs_nonneg _)).trans h2.le
  have hm1 : m ≤ r' / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have := h.tTor_gauge l₀ hσ hσδ (fun x => expSU (p.1 • φ x)) (fun f => by
    have a1 := YMFlow.Lib.Resolvent.absSU_mul hN (expSU (p.1 • φ f.1) * S1.Vs A p.2 f) (expSU (p.1 • φ f.tgt))⁻¹
    have a2 := YMFlow.Lib.Resolvent.absSU_mul hN (expSU (p.1 • φ f.1)) (S1.Vs A p.2 f)
    rw [YMFlow.Lib.Resolvent.absSU_inv] at a1
    simp only [gaugeAct]
    linarith [hγ f.1, hγ f.tgt, hV f]) (fun x => (hγ x).trans hm2)
  exact this

/-- **The Ward identity on a torus**: `D²G(0)[A, ∇φ] = 0` for `G = t ∘ exp`. -/
theorem TorOK.ward (h : TorOK K W Lc Ustar H δ C r r' cH) {S : Type} [Fintype S]
    (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N) (hr' : 0 < r')
    (hC2 : ContDiffAt ℝ 2 (fun B => tTor K (W 0) Ustar l₀ (expField B)) 0)
    (φ : Pt (Torus Lc) → Lie N) (A : Field (Torus Lc) (Lie N)) :
    fderiv ℝ (fderiv ℝ (fun B => tTor K (W 0) Ustar l₀ (expField B))) 0 A (grad φ) = 0 := by
  set G := fun B : Field (Torus Lc) (Lie N) => tTor K (W 0) Ustar l₀ (expField B)
  set Z := Zg φ A
  have hZ : ContDiffAt ℝ 2 Z 0 := contDiffAt_Zg φ A
  have hZ0 : Z 0 = 0 := by
    funext e
    show lg N _ = 0
    rw [Zg_mat_zero]
    simp [lg, lmat_one]
  have hD0 : fderiv ℝ G 0 = 0 := h.fderiv_tTor_zero l₀ (hC2.differentiableAt (by norm_num)) hr'
  have hDG :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDZ :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hGev : ∀ᶠ y in 𝓝 (0 : Field (Torus Lc) (Lie N)), DifferentiableAt ℝ G y :=
    (hC2.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hZev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ Z p :=
    (hZ.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hGZ : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ G (Z p) := by
    have hcz : Tendsto Z (𝓝 0) (𝓝 0) := by
      have := hZ.continuousAt.tendsto; rwa [hZ0] at this
    exact hcz.eventually hGev
  have hall := ((h.inv_Zg l₀ hr' φ A).and hGZ).and hZev
  obtain ⟨ε₀, hε₀, hP⟩ := Metric.eventually_nhds_iff.1 hall
  -- the first derivative along `s` vanishes for small `t`
  set w : ℝ → Field (Torus Lc) (Lie N) := fun t => fderiv ℝ Z (0, t) (1, 0)
  set L : ℝ → (Field (Torus Lc) (Lie N) →L[ℝ] ℝ) := fun t => fderiv ℝ G (Z (0, t))
  have hk : ∀ t : ℝ, |t| < ε₀ → L t (w t) = 0 := by
    intro t ht
    have hpt : ∀ s : ℝ, |s| < ε₀ → dist ((s, t) : ℝ × ℝ) 0 < ε₀ := fun s hs => by
      simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]; exact max_lt hs ht
    obtain ⟨⟨-, hG1⟩, hZ1⟩ := hP (hpt 0 (by simpa using hε₀))
    have hc : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
    have h1 : HasDerivAt (fun s : ℝ => G (Z (s, t))) (L t (w t)) 0 :=
      hG1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hZ1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc rfl) rfl
    have h2 : (fun s : ℝ => G (Z (s, t))) =ᶠ[𝓝 0] fun _ => G (Z (0, t)) := by
      have : ∀ᶠ s : ℝ in 𝓝 0, |s| < ε₀ := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hε₀))
      filter_upwards [this] with s hs
      exact (hP (hpt s hs)).1.1
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (G (Z (0, t)))).congr_of_eventuallyEq h2)
  have hk0 : HasDerivAt (fun t => L t (w t)) 0 0 := by
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε₀ := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hε₀))
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (this.mono fun t ht => hk t ht)
  -- the derivative by the product rule
  have hc0 : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  have hZt : HasDerivAt (fun t => Z (0, t)) (fderiv ℝ Z 0 (0, 1)) 0 := by
    exact (hZ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc0 rfl
  have hL : HasDerivAt L (fderiv ℝ (fderiv ℝ G) 0 (fderiv ℝ Z 0 (0, 1))) 0 := by
    have h2 := hDG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hZt hZ0.symm
    exact h2
  have hw : HasDerivAt w (fderiv ℝ (fderiv ℝ Z) 0 (0, 1) (1, 0)) 0 := by
    have h1 : HasDerivAt (fun t => fderiv ℝ Z (0, t)) (fderiv ℝ (fderiv ℝ Z) 0 (0, 1)) 0 := by
      have h2 := hDZ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc0 rfl
      exact h2
    exact h1.clm_apply (hasDerivAt_const (0 : ℝ) ((1, 0) : ℝ × ℝ)) |>.congr_deriv (by simp)
  have hprod := hL.clm_apply hw
  have huniq := hprod.unique hk0
  have hL0 : L 0 = 0 := by
    show fderiv ℝ G (Z (0, 0)) = 0
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hZ0, hD0]
  rw [hL0, zero_apply, add_zero] at huniq
  -- identify the two directions
  have hA : fderiv ℝ Z 0 (0, 1) = A := by
    have h2 : HasDerivAt (fun t : ℝ => Z (0, t)) A 0 := by
      have : HasDerivAt (fun t : ℝ => t • A) A 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const A
      exact this.congr_of_eventuallyEq (Zg_zero_left φ A)
    exact hZt.unique h2
  have hφ : w 0 = -grad φ := by
    have h1 : HasDerivAt (fun s : ℝ => Z (s, 0)) (w 0) 0 := by
      have hc : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      exact (hZ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc rfl
    rw [← neg_grad_eq]
    exact h1.unique (hasDerivAt_Zg_left φ A (hZ.differentiableAt (by norm_num)))
  rw [hA, hφ, map_neg, neg_eq_zero] at huniq
  exact huniq

end YMFlow.M2.Proofs.FixedField.P1
