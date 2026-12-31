module

public import YMFlow.Lib.Laplace.RQ19
public import YMFlow.Lib.Laplace.RQ15
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Taylor.Taylor13

/-!
# Laplace's expansion on a torus (`NiceExp`)

`LapSetup` on the torus (`exists_lapSetup`) and the expansion in powers of `β` (`LapSetup.nice`) with
`s = β^{-1/2}` and the regions `R(c')`, `c' ≤ c₀` (they contain the balls of radius `c'/2` around `c(B)`
for small `B`). The radii come from l.criticalfield (i) (the region radius `c₀`, the coarse radius `r'`, the
Hessian constant `c_H`) and the chart of the Laplace radius `ε₀`.

Taken from `YMFlow.M3.Proofs.Reproduction.TNice`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem sqrt_inv_facts {β : ℝ} (hβ : 0 < β) :
    (((Real.sqrt β)⁻¹) ^ 2)⁻¹ = β ∧ ((Real.sqrt β)⁻¹) ^ 6 = β ^ (-3 : ℝ) := by
  have h2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  refine ⟨by rw [inv_pow, h2, inv_inv], ?_⟩
  rw [inv_pow, show Real.sqrt β ^ 6 = (Real.sqrt β ^ 2) ^ 3 by ring, h2, Real.rpow_neg hβ.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`NiceExp` from the critical-field facts on one torus.** -/
theorem niceExp_of (H : HaarChart N) (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (W0 : LocalAction N c Cj) (hW0 : W 0 = W0) (Lc : ℕ+) {c₀ r' cH η : ℝ} (hc₀ : 0 < c₀) (hH : 4 * c₀ < H.r)
    (hδ : 4 * c₀ ≤ K.δ₀ / 4) (hη : ∀ V : SU N, absSU V ≤ η → expSU (logSU V) = V) (hc₀η : c₀ / 2 ≤ η)
    (hr' : 0 < r') (hcH : 0 < cH)
    (hex : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃! U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 c₀ V U)
    (hhalf : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∀ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 c₀ V U → ∀ e, absSU (U e) ≤ c₀ / 2)
    (hhess : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∀ A₀ : Field (Torus (K.fineSide Lc)) (Lie N), (∀ e, inTreeT K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * c₀) →
        _root_.YMFlow.M2.HessGeT (hessExpT K W0 V A₀) cH)
    (hsm : ∀ Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N),
      _root_.YMFlow.M2.IsCritFamT K W0 c₀ r' Ustar →
        ∀ V₀ : Field (Torus Lc) (SU N), (∀ f, absSU (V₀ f) < r') →
          ∀ (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ),
            SmoothSlicesAt j (_root_.YMFlow.M2.coarseChart
              (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0)
    (hlog : ∀ c', 0 < c' → c' ≤ c₀ → ∀ V : SU N, absSU V ≤ c' → ∃ X : Lie N, ‖X‖ ≤ 2 * c' ∧ expSU X = V) :
    ∃ γ, NiceExp K W Lc γ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨θ, cc, r₀, r₁, hS, hθ, hsmall⟩ :=
    exists_lapSetup H K W W0 Lc hc₀ hH hδ hη hc₀η hr' hcH hex hhalf hhess hsm
  obtain ⟨γ, hγ, hb⟩ := hS.nice
  refine ⟨γ, hγ, c₀, hc₀, by linarith, fun c' hc' hcc => ?_⟩
  obtain ⟨r, hr, hrr₀, hcB⟩ := hsmall (c' / 2) (by positivity)
  obtain ⟨s₁, C, hs₁, hbd⟩ := hb (R' := regionR K.b (K.fineSide Lc) N c₀ c')
    (isClosed_regionR _ _ _ _ _).measurableSet (regionR_mono _ _ _ hcc) (ρ' := c' / 2) (by positivity) hrr₀
    (fun B hB => closedBall_subset_regionR hN le_rfl (by linarith) (hcB B hB))
  set d : ℝ := (Fintype.card (FreeT K.b (K.fineSide Lc) × LieIdx N) : ℝ)
  refine ⟨r, C, (s₁ ^ 2)⁻¹, fun β => -(d * Real.log (Real.sqrt β)⁻¹), hr, by positivity,
    fun β hβ B hB => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  set s := (Real.sqrt β)⁻¹ with hsdef
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hβ0)
  obtain ⟨hs2, hs6⟩ := sqrt_inv_facts hβ0
  have hss : s ≤ s₁ := by
    have h1 : s₁⁻¹ ≤ Real.sqrt β := by
      rw [show s₁⁻¹ = Real.sqrt ((s₁ ^ 2)⁻¹) by rw [Real.sqrt_inv, Real.sqrt_sq hs₁.le]]
      exact Real.sqrt_le_sqrt hβ
    calc s = (Real.sqrt β)⁻¹ := rfl
      _ ≤ (s₁⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hs₁) h1
      _ = s₁ := inv_inv s₁
  have hI : laplaceIntV K W Lc c' β (expField B) =
      lapI (phiT K W0 Lc θ) (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c₀ c') B s := by
    rw [lapI_eq_laplaceIntV H K W W0 hW0 Lc θ hc'.le hcc (by linarith) (by linarith) hθ (hlog c' hc' hcc) B hs,
      hs2]
  obtain ⟨hpos, hbound⟩ := hbd B (by simpa using hB) s ⟨hs, hss⟩
  rw [hI]
  refine ⟨hpos, ?_⟩
  rw [hs2, hs6] at hbound
  rw [show ∀ x : ℝ, -x - -(d * Real.log s) = -x + d * Real.log s from fun x => by ring]
  exact hbound

/-- **`NiceExp` on every torus**, for every family of actions whose `W_0` is `W_{∞,0}`. -/
theorem exists_niceExp (K : Construction N ε) (hCF : _root_.YMFlow.M2.CriticalField.Stmt N ε K)
    (hLR : _root_.YMFlow.M2.LaplaceRadius.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : _root_.YMFlow.M2.PertFlow K q)
    {q' : ℕ} (W : Fin (q' + 1) → LocalAction N Fd.c Fd.Cj) (hW0 : W 0 = Fd.Winf 0) (Lc : ℕ+) :
    ∃ γ, NiceExp K W Lc γ := by
  have hN : 0 < N := by have := K.two_le_N; omega
  obtain ⟨ε₀, hε₀, -, -, ⟨⟨H, hHr⟩, hchart⟩, -⟩ := hLR Fd.c Fd.Cj 0
  obtain ⟨c₀C, hc₀C, hc₀C16, hCFr⟩ := hCF.2 q hq Fd
  obtain ⟨η, hη, hηV⟩ := YMFlow.Lib.Taylor.expSU_logSU_of_absSU hN
  set c₀ := min (ε₀ / 2) (min c₀C (2 * η)) with hc₀def
  have hc₀ : 0 < c₀ := lt_min (by positivity) (lt_min hc₀C (by positivity))
  have h1 : c₀ ≤ ε₀ / 2 := min_le_left _ _
  have h2 : c₀ ≤ c₀C := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c₀ ≤ 2 * η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, hsr⟩ := hCFr c₀ hc₀ h2
  obtain ⟨⟨cH, hcH, -, -, hT, -, -⟩, -, -⟩ := hsr s hs le_rfl
  obtain ⟨hTV, hTsm⟩ := hT Lc (K.fineSide Lc) rfl
  exact niceExp_of H K W (Fd.Winf 0) hW0 Lc hc₀ (by linarith) (by linarith) hηV (by linarith) hs hcH
    (fun V hV => (hTV V hV).1) (fun V hV => (hTV V hV).2.1) (fun V hV => (hTV V hV).2.2.2) hTsm
    (fun c' hc' hcc V hV => (hchart c' hc' (by linarith) V hV).exists)

end YMFlow.Lib.Laplace
