module

public import YMFlow.M2.Proofs.FixedField.P1.TGauge
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Critical.XM3

/-!
# l.fixedfield (i), helper: coarse gauge transformations on `ℤ⁴`

For a coarse gauge `γ` on `ℤ⁴`, `γ̄ = γ ∘ ⌊·/b⌋` is constant on the cells, so it is one on the tree links;
`Φ(γ̄U', γ̄U, γV) = Φ(U', U, V)` for fine fields with small links (`phiDiffZ_gauge`), the critical point moves
along (`isCriticalZ_gauge`), and by the uniqueness of l.criticalfield (i) `U_*(γV) = γ̄U_*(V)`
(`ustarZ_gauge`). With l.criticalfield (iii) at `t = 0`, `U_*(1) = 1` (`ustarZ_one`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P2

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem cellZ_add_coarseZ {b : ℕ} (hb : 0 < b) (x y : Pt ℤ) : cellZ b (x + coarseZ b y) = cellZ b x + y := by
  funext α
  simp only [cellZ, coarseZ, Pi.add_apply]
  rw [Int.add_mul_ediv_left _ _ (by exact_mod_cast hb.ne')]

/-- A tree link of `ℤ⁴` does not leave its cell. -/
theorem cellZ_tgt_of_inTree {b : ℕ} (hb0 : 0 < b) {e : Link ℤ} (he : inTree b e) :
    cellZ b e.tgt = cellZ b e.1 := by
  obtain ⟨x, i⟩ := e
  obtain ⟨h1, -⟩ := he
  have hb : (0 : ℤ) < b := by exact_mod_cast hb0
  funext α
  simp only [cellZ, Link.tgt, Pi.add_apply, unit, Pi.single_apply]
  split_ifs with hα
  · subst hα
    have h0 := Int.emod_nonneg (x α) hb.ne'
    have e1 : x α + 1 = (x α % b + 1) + b * (x α / b) := by
      have := Int.mul_ediv_add_emod (x α) b; linarith
    rw [e1, Int.add_mul_ediv_left _ _ hb.ne', Int.ediv_eq_zero_of_lt (by omega) (by simpa using h1),
      zero_add]
  · simp

/-- The fine gauge `γ̄ = γ ∘ ⌊·/b⌋`, constant on the cells. -/
def gbarZ (b : ℕ) (γ : Gauge ℤ N) : Gauge ℤ N := fun x => γ (cellZ b x)

theorem gaugeAct_gbarZ_tree {b : ℕ} (hb : 0 < b) (γ : Gauge ℤ N) (U : Field ℤ (SU N)) {e : Link ℤ} (he : inTree b e)
    (hU : U e = 1) : gaugeAct (gbarZ b γ) U e = 1 := by
  simp only [gaugeAct, gbarZ, hU, mul_one, cellZ_tgt_of_inTree hb he, mul_inv_cancel]

/-- `q_i(θ_{by}(γ̄U)) = γ_y q_i(θ_{by}U) γ_{y+e_i}⁻¹` for fine fields with links at most `a`, `4a ≤ δ₀`. -/
theorem q_gbarZ (K : Construction N ε) (hN : 0 < N) (γ : Gauge ℤ N) (U : Field ℤ (SU N)) {a : ℝ}
    (ha : 4 * a ≤ K.δ₀) (hU : ∀ e, absSU (U e) ≤ a) (f : Link ℤ) :
    K.q f.2 (translate (coarseZ K.b f.1) (gaugeAct (gbarZ K.b γ) U)) =
      γ f.1 * K.q f.2 (translate (coarseZ K.b f.1) U) * (γ (f.1 + unit f.2))⁻¹ := by
  have hb : 0 < K.b := by have := K.three_le_b; omega
  set v := coarseZ K.b f.1
  rw [YMFlow.Lib.Misc.translate_gaugeAct]
  have hb1 : ∀ e, absSU (translate v U e) ≤ a := fun e => hU _
  have hP : ∀ p, absSU (hol (translate v U) p) ≤ K.δ₀ := fun p =>
    (YMFlow.Lib.Resolvent.absSU_hol_le hN _ hb1 p).trans ha
  rw [YMFlow.Lib.Torus.q_gauge K _ _ f.2 hP (fun p => by
    rw [YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Haar.absSU_conj]; exact hP p)]
  have e0 : gbarZ K.b γ ((0 : Pt ℤ) + v) = γ f.1 := by
    simp only [gbarZ, zero_add, v, YMFlow.Lib.Critical.cellZ_coarseZ_m2 hb]
  have e1 : gbarZ K.b γ (coarseZ K.b (unit f.2) + v) = γ (f.1 + unit f.2) := by
    simp only [gbarZ, v, cellZ_add_coarseZ hb, YMFlow.Lib.Critical.cellZ_coarseZ_m2 hb, add_comm]
  simp only [e0, e1]

/-- `Φ(γ̄U', γ̄U, γV) = Φ(U', U, V)` for fine fields with links at most `a`, `4a ≤ δ₀`. -/
theorem phiDiffZ_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) (hN : 0 < N) (γ : Gauge ℤ N)
    (U₀ U V : Field ℤ (SU N)) {a : ℝ} (ha : 4 * a ≤ K.δ₀) (hU₀ : ∀ e, absSU (U₀ e) ≤ a)
    (hU : ∀ e, absSU (U e) ≤ a) :
    PhiDiffZ K W0 (gaugeAct γ V) (gaugeAct (gbarZ K.b γ) U₀) (gaugeAct (gbarZ K.b γ) U) =
      PhiDiffZ K W0 V U₀ U := by
  unfold PhiDiffZ
  rw [YMFlow.Lib.Torus.diff_gauge]
  congr 1
  refine tsum_congr fun f => ?_
  rw [q_gbarZ K hN γ U ha hU f, q_gbarZ K hN γ U₀ ha hU₀ f]
  have e : ∀ Q : SU N, gaugeAct γ V f * (γ f.1 * Q * (γ (f.1 + unit f.2))⁻¹)⁻¹ =
      γ f.1 * (V f * Q⁻¹) * (γ f.1)⁻¹ := fun Q => by
    simp only [gaugeAct, Link.tgt]; group
  rw [e, e, YMFlow.Lib.Haar.rho_conj, YMFlow.Lib.Haar.rho_conj]

/-- The gauge transform of a field of the region with links at most `r/2` by `γ̄`, `|γ| ≤ r/4`, is in the
region. -/
theorem inRegionZ_gauge (K : Construction N ε) (hN : 0 < N) {r : ℝ} (γ : Gauge ℤ N) (U : Field ℤ (SU N))
    (hU1 : ∀ e, inTree K.b e → U e = 1) (hU : ∀ e, absSU (U e) ≤ r / 2) (hγ : ∀ x, absSU (γ x) ≤ r / 4) :
    InLaplaceRegionZ K r (gaugeAct (gbarZ K.b γ) U) := by
  refine ⟨fun e he => gaugeAct_gbarZ_tree (by have := K.three_le_b; omega) γ U he (hU1 e he), fun e _ => ?_⟩
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (gbarZ K.b γ e.1 * U e) (gbarZ K.b γ e.tgt)⁻¹
  have h2 := YMFlow.Lib.Resolvent.absSU_mul hN (gbarZ K.b γ e.1) (U e)
  rw [YMFlow.Lib.Resolvent.absSU_inv] at h1
  have h3 := hγ (cellZ K.b e.1)
  have h4 := hγ (cellZ K.b e.tgt)
  simp only [gaugeAct, gbarZ] at h1 h2 ⊢
  linarith [hU e]

/-- **The critical point moves with the gauge** on `ℤ⁴`. -/
theorem isCriticalZ_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) (hN : 0 < N) {r : ℝ}
    (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀) {V U : Field ℤ (SU N)} (hU : IsCriticalZ K W0 r V U)
    (γ : Gauge ℤ N) (hreg : InLaplaceRegionZ K r (gaugeAct (gbarZ K.b γ) U)) :
    IsCriticalZ K W0 r (gaugeAct γ V) (gaugeAct (gbarZ K.b γ) U) := by
  obtain ⟨⟨hT, hF⟩, -, hD⟩ := hU
  refine ⟨hreg, hreg.1, fun e he X => ?_⟩
  set X' := adSU (gbarZ K.b γ e.1)⁻¹ X
  have hc := hD e he X'
  have hUr : ∀ e', absSU (U e') ≤ r := fun e' => by
    by_cases ht : inTree K.b e'
    · rw [hT e' ht, YMFlow.Lib.SUChart.absSU_one' hN]; exact hr.le
    · exact hF e' ht
  have hev : ∀ᶠ s : ℝ in 𝓝 0, |s| * ‖X'‖ ≤ r := by
    have hct : Continuous fun s : ℝ => |s| * ‖X'‖ := continuous_abs.mul continuous_const
    exact (hct.tendsto 0).eventually (ge_mem_nhds (by simpa using hr))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hev] with s hs
  show PhiDiffZ K W0 (gaugeAct γ V) (gaugeAct (gbarZ K.b γ) U)
      (expMul (s • atLink e X) (gaugeAct (gbarZ K.b γ) U)) =
    PhiDiffZ K W0 V U (expMul (s • atLink e X') U)
  rw [P1.expMul_gaugeAct, P1.adSU_smul_atLink]
  refine phiDiffZ_gauge K W0 hN γ _ _ V (a := 2 * r) (by linarith) (fun e' => by linarith [hUr e'])
    fun e' => ?_
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (expSU ((s • atLink e X') e')) (U e')
  have h2 := YMFlow.Lib.SUChart.absSU_expSU_le hN ((s • atLink e X') e')
  have h3 : ‖(s • atLink e X') e'‖ ≤ |s| * ‖X'‖ := by
    by_cases he' : e' = e
    · subst he'; simp [atLink, norm_smul]
    · simp [atLink, he']; positivity
  show absSU (expSU ((s • atLink e X') e') * U e') ≤ 2 * r
  linarith [hUr e']

/-- **`U_*(γV) = γ̄U_*(V)`** on `ℤ⁴`, for `|γ| ≤ r/4` and `V`, `γV` in the coarse ball. -/
theorem ustarZ_gauge {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hB : CritField.Body K W0 r r') (hN : 0 < N) (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) {V : Field ℤ (SU N)} (hV : ∀ f, absSU (V f) ≤ r')
    (γ : Gauge ℤ N) (hγV : ∀ f, absSU (gaugeAct γ V f) ≤ r') (hγ : ∀ x, absSU (γ x) ≤ r / 4) :
    Ustar (gaugeAct γ V) = gaugeAct (gbarZ K.b γ) (Ustar V) := by
  obtain ⟨_, _, hZ, -, -, -⟩ := hB
  have hc := (hfam V hV).1.1
  have hhalf := (hZ V hV).2.1 _ hc
  exact (hZ _ hγV).1.unique (hfam _ hγV).1.1
    (isCriticalZ_gauge K W0 hN hr hr8 hc γ (inRegionZ_gauge K hN γ _ hc.1.1 hhalf hγ))

/-- **`U_*(1) = 1`** on `ℤ⁴` (l.criticalfield (iii) at `t = 0` and the uniqueness of (i)). -/
theorem ustarZ_one {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hB : CritField.Body K W0 r r') (hIII : CriticalField.PartIII K W0 r r') (hN : 0 < N) (hr : 0 < r)
    (hr' : 0 < r') {Ustar : Field ℤ (SU N) → Field ℤ (SU N)}
    {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (X : Lie N) (hX : ‖X‖ = 1) : Ustar 1 = 1 := by
  obtain ⟨_, _, hZ, -, -, -⟩ := hB
  obtain ⟨t₀, ht₀, hIII⟩ := hIII
  have h1 : ∀ f, absSU ((1 : Field ℤ (SU N)) f) ≤ r' := fun f => by
    show absSU (1 : SU N) ≤ r'
    rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hr'.le
  have hst := (hIII X hX).1 0 (by simpa using ht₀.le)
  have hm0 : magField X 0 = 1 := by
    funext f; simp [magField, YMFlow.Lib.SUChart.expSU_zero']
  rw [hm0, YMFlow.Lib.Taylor.magTilde_zero] at hst
  have hcrit : IsCriticalZ K W0 r 1 1 := by
    refine ⟨⟨fun _ _ => rfl, fun _ _ => ?_⟩, hst⟩
    show absSU (1 : SU N) ≤ r
    rw [YMFlow.Lib.SUChart.absSU_one' hN]; exact hr.le
  exact (hZ 1 h1).1.unique (hfam 1 h1).1.1 hcrit

end YMFlow.M2.Proofs.FixedField.P2
