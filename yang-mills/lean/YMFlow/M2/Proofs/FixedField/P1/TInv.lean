module

public import YMFlow.M2.Proofs.FixedField.P1.THess
public import YMFlow.M2.Proofs.FixedField.S1.Crit
public import YMFlow.Lib.Misc.Misc19

/-!
# l.fixedfield (i), helper: the colour trace of `log 𝒞` on a torus is gauge invariant

`t(V) = Σ_{l} Σ_α log 𝒞(V)(l_α, l_α)` over a set of free links `l` (all colours): with
`U_*(γV) = ḡU_*(V)` and `log 𝒞(γV) = R log 𝒞(V) Rᵀ` (`R` block orthogonal) it is invariant under every coarse
gauge `γ` near one (`tTor_gauge`) and under every constant gauge (`tTor_const`), for `V = exp(σB)` in the
coarse ball. The derivative of `B ↦ t(exp B)` at `0` vanishes (`fderiv_tTor_zero`: invariance under the
constant gauges, `Lib.Misc.invariant_functional`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Matrix

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The colour trace over a family of free links. -/
def cellTr {b : ℕ} {Lf : ℕ+} {S : Type} [Fintype S] (l₀ : S → FreeLinkT b Lf N)
    (L : Matrix (FreeLinkT b Lf N) (FreeLinkT b Lf N) ℝ) : ℝ :=
  ∑ i, ∑ α, L (mvT (l₀ i) α) (mvT (l₀ i) α)

theorem cellTr_conj {b : ℕ} {Lf : ℕ+} {S : Type} [Fintype S] (l₀ : S → FreeLinkT b Lf N)
    (g : Gauge (Torus Lf) N) (L : Matrix (FreeLinkT b Lf N) (FreeLinkT b Lf N) ℝ) :
    cellTr l₀ (adMat (b := b) g * L * (adMat g)ᵀ) = cellTr l₀ L :=
  Finset.sum_congr rfl fun i _ => link_trace_conj g L (l₀ i)

/-- `t(V)`: the colour trace of `log 𝒞(V)` at `U_*(V)`. -/
def tTor (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc : ℕ+}
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) {S : Type} [Fintype S]
    (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N) (V : Field (Torus Lc) (SU N)) : ℝ :=
  cellTr l₀ (logCfieldT K W0 V (Ustar V))

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} {H : HaarChart N}
  {δ C r r' cH : ℝ}

/-- The hypotheses on one torus. -/
structure TorOK (K : Construction N ε) (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)) (H : HaarChart N)
    (δ C r r' cH : ℝ) : Prop where
  hN : 0 < N
  hR : S1.Rad K W Lc H δ C
  hT : S1.CritT K (W 0) Lc r r' cH Ustar
  hB : CritField.Body K (W 0) r r'
  hrδ : 3 * C * r ≤ δ
  hr : 0 < r
  hr8 : 8 * r ≤ K.δ₀
  hcH : 0 < cH

theorem TorOK.sig (h : TorOK K W Lc Ustar H δ C r r' cH) {B : Field (Torus Lc) (Lie N)} {σ : ℝ}
    (hσ : |σ| * ‖B‖ ≤ r') (hσδ : |σ| * ‖B‖ ≤ 2 * δ) : S1.SigOK K W Ustar B H δ C r r' cH σ :=
  ⟨h.hN, h.hR, h.hT, h.hrδ, h.hr, hσ, hσδ⟩

theorem TorOK.logC_gauge (h : TorOK K W Lc Ustar H δ C r r' cH) {B : Field (Torus Lc) (Lie N)} {σ : ℝ}
    (hσ : |σ| * ‖B‖ ≤ r') (hσδ : |σ| * ‖B‖ ≤ 2 * δ) (γ : Gauge (Torus Lc) N) :
    logCfieldT K (W 0) (gaugeAct γ (S1.Vs B σ)) (gaugeAct (gbar K.b Lc γ) (Ustar (S1.Vs B σ))) =
      adMat (b := K.b) (gbar K.b Lc γ) * logCfieldT K (W 0) (S1.Vs B σ) (Ustar (S1.Vs B σ)) *
        (adMat (gbar K.b Lc γ))ᵀ := by
  have hs := h.sig hσ hσδ
  have hV := hs.vs
  have hc := h.hT.crit _ hV
  refine logCfieldT_gauge K (W 0) rfl h.hN h.hr h.hr8 γ _ _ (fun e => ?_)
    ((hs.smooth.of_le (by norm_num)).congr_of_eventuallyEq hs.eventuallyEq) h.hcH
    (h.hT.hessT _ hV _ hc.2.1)
  have := h.hT.half _ hV e
  linarith [h.hr]

/-- **`t(γV) = t(V)`** for `|γ| ≤ r/4`, `V = exp(σB)` and `γV` in the coarse ball. -/
theorem TorOK.tTor_gauge (h : TorOK K W Lc Ustar H δ C r r' cH) {S : Type} [Fintype S]
    (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N) {B : Field (Torus Lc) (Lie N)} {σ : ℝ}
    (hσ : |σ| * ‖B‖ ≤ r') (hσδ : |σ| * ‖B‖ ≤ 2 * δ) (γ : Gauge (Torus Lc) N)
    (hγV : ∀ f, absSU (gaugeAct γ (S1.Vs B σ) f) ≤ r') (hγ : ∀ x, absSU (γ x) ≤ r / 4) :
    tTor K (W 0) Ustar l₀ (gaugeAct γ (S1.Vs B σ)) = tTor K (W 0) Ustar l₀ (S1.Vs B σ) := by
  have hV := (h.sig hσ hσδ).vs
  unfold tTor
  rw [ustar_gauge h.hB rfl h.hN h.hr h.hr8 h.hT.crit hV γ hγV hγ, h.logC_gauge hσ hσδ, cellTr_conj]

/-- The constant gauges keep the region. -/
theorem ustar_const {W0 : LocalAction N c Cj} {r r' : ℝ} (hB : CritField.Body K W0 r r') (hN : 0 < N)
    (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀) {UstarT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
    (hfam : IsCritFamT K W0 r r' UstarT) {V : Field (Torus Lc) (SU N)} (hV : ∀ f, absSU (V f) ≤ r')
    (g : SU N) :
    UstarT (gaugeAct (fun _ => g) V) = gaugeAct (gbar K.b Lc (fun _ => g)) (UstarT V) := by
  obtain ⟨_, _, -, -, hTB, -⟩ := hB
  obtain ⟨h1, -⟩ := hTB Lc (K.fineSide Lc) rfl
  have hc := hfam V hV
  have hgV : ∀ f, absSU (gaugeAct (fun _ => g) V f) ≤ r' := fun f => by
    simp only [gaugeAct]; rw [YMFlow.Lib.Haar.absSU_conj]; exact hV f
  have hreg : InLaplaceRegionT K r (gaugeAct (gbar K.b Lc (fun _ => g)) (UstarT V)) := by
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [gaugeAct, gbar, hc.2.1.1 e he, mul_one, mul_inv_cancel]
    · simp only [gaugeAct, gbar]; rw [YMFlow.Lib.Haar.absSU_conj]; exact hc.2.1.2 e he
  exact (h1 _ hgV).1.unique (hfam _ hgV) (isCriticalT_gauge K W0 rfl hN hr hr8 hc _ hreg)

theorem TorOK.tTor_const (h : TorOK K W Lc Ustar H δ C r r' cH) {S : Type} [Fintype S]
    (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N) {B : Field (Torus Lc) (Lie N)} {σ : ℝ}
    (hσ : |σ| * ‖B‖ ≤ r') (hσδ : |σ| * ‖B‖ ≤ 2 * δ) (g : SU N) :
    tTor K (W 0) Ustar l₀ (gaugeAct (fun _ => g) (S1.Vs B σ)) = tTor K (W 0) Ustar l₀ (S1.Vs B σ) := by
  have hV := (h.sig hσ hσδ).vs
  unfold tTor
  rw [ustar_const h.hB h.hN h.hr h.hr8 h.hT.crit hV g, h.logC_gauge hσ hσδ, cellTr_conj]

/-- `exp(Ad_g B) = g exp(B) g⁻¹`. -/
theorem expField_ad {R : Type} [CommRing R] (g : SU N) (B : Field R (Lie N)) :
    expField (fun e => adSU g (B e)) = gaugeAct (fun _ => g) (expField B) := by
  funext e
  simp only [expField, gaugeAct, YMFlow.Lib.SUChart.expSU_adSU]

/-- **`D(t ∘ exp)(0) = 0`**, when `t ∘ exp` is differentiable at `0`. -/
theorem TorOK.fderiv_tTor_zero (h : TorOK K W Lc Ustar H δ C r r' cH) {S : Type} [Fintype S]
    (l₀ : S → FreeLinkT K.b (K.fineSide Lc) N)
    (hd : DifferentiableAt ℝ (fun B => tTor K (W 0) Ustar l₀ (expField B)) 0) (hr' : 0 < r') :
    fderiv ℝ (fun B => tTor K (W 0) Ustar l₀ (expField B)) 0 = 0 := by
  set G := fun B : Field (Torus Lc) (Lie N) => tTor K (W 0) Ustar l₀ (expField B)
  have hδ := h.hR.δ_pos
  -- invariance of `G` under `Ad_g` near `0`
  have hinv : ∀ g : SU N, ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)),
      G (fun e => adSU g (B e)) = G B := by
    intro g
    have hb : ∀ᶠ B in 𝓝 (0 : Field (Torus Lc) (Lie N)), ‖B‖ < min r' (2 * δ) :=
      (continuous_norm.tendsto' 0 0 norm_zero).eventually (gt_mem_nhds (lt_min hr' (by linarith)))
    filter_upwards [hb] with B hB
    have h1 : |(1 : ℝ)| * ‖B‖ ≤ r' := by rw [abs_one, one_mul]; exact (lt_min_iff.1 hB).1.le
    have h2 : |(1 : ℝ)| * ‖B‖ ≤ 2 * δ := by rw [abs_one, one_mul]; exact (lt_min_iff.1 hB).2.le
    have e1 : S1.Vs B 1 = expField B := by simp [S1.Vs]
    have := h.tTor_const l₀ h1 h2 g
    rw [e1, ← expField_ad] at this
    exact this
  -- the linear map `Ad_g` on fields
  have hlin : ∀ g : SU N, ∃ T : Field (Torus Lc) (Lie N) →L[ℝ] Field (Torus Lc) (Lie N),
      ∀ B, T B = fun e => adSU g (B e) := by
    intro g
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := fun B e => adSU g (B e)
        map_add' := fun B B' => by funext e; exact YMFlow.Lib.SUChart.adSU_add g _ _
        map_smul' := fun a B => by funext e; exact YMFlow.Lib.SUChart.adSU_smul g a _ }, fun B => rfl⟩
  have hD : ∀ (g : SU N) (B : Field (Torus Lc) (Lie N)),
      fderiv ℝ G 0 (fun e => adSU g (B e)) = fderiv ℝ G 0 B := by
    intro g B
    obtain ⟨T, hT⟩ := hlin g
    have hT0 : T 0 = 0 := map_zero T
    have hc : HasFDerivAt (G ∘ T) ((fderiv ℝ G 0).comp T) 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G 0) (T 0) := by rw [hT0]; exact hd.hasFDerivAt
      exact h1.comp 0 T.hasFDerivAt
    have he : G ∘ T =ᶠ[𝓝 0] G := (hinv g).mono fun B hB => by simp only [Function.comp_apply, hT]; exact hB
    have := (hc.congr_of_eventuallyEq he.symm).unique hd.hasFDerivAt
    calc fderiv ℝ G 0 (fun e => adSU g (B e)) = (fderiv ℝ G 0).comp T B := by
          rw [ContinuousLinearMap.comp_apply, hT]
      _ = fderiv ℝ G 0 B := by rw [this]
  -- each link gives an invariant functional
  have hlink : ∀ (e : Link (Torus Lc)) (Y : Lie N), fderiv ℝ G 0 (atLink e Y) = 0 := by
    intro e
    let f : Lie N →ₗ[ℝ] ℝ :=
      { toFun := fun Y => fderiv ℝ G 0 (atLink e Y)
        map_add' := fun Y Y' => by
          rw [← map_add]; congr 1; funext e'; by_cases he : e' = e <;> simp [atLink, he]
        map_smul' := fun a Y => by
          rw [RingHom.id_apply, smul_eq_mul, ← smul_eq_mul, ← map_smul]; congr 1
          funext e'; by_cases he : e' = e <;> simp [atLink, he] }
    have hf : ∀ (V : SU N) (X : Lie N), f (adSU V X) = f X := by
      intro V X
      show fderiv ℝ G 0 (atLink e (adSU V X)) = fderiv ℝ G 0 (atLink e X)
      rw [← hD V (atLink e X)]
      congr 1; funext e'; by_cases he : e' = e
      · subst he; simp [atLink]
      · simp [atLink, he, YMFlow.Lib.SUChart.adSU_zero]
    have := YMFlow.Lib.Misc.invariant_functional f hf
    intro Y
    exact LinearMap.congr_fun this Y
  ext B
  have hB : B = ∑ e, atLink e (B e) := by
    funext e'; simp [Finset.sum_apply, atLink, Pi.single_apply]
  rw [hB, map_sum]
  simp [hlink]

end YMFlow.M2.Proofs.FixedField.P1
