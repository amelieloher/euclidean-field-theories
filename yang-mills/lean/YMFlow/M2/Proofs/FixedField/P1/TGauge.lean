module

public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Critical.Critical07
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06

/-!
# l.fixedfield (i), helper: coarse gauge transformations on a torus

For a coarse gauge `γ` on the torus of side `L_c`, `γ̄ = γ ∘ ⌊·/b⌋` is constant on the cells, so it is one on
the tree links; `Φ(γ̄U, γV) = Φ(U, V)` for fine fields with small plaquettes (`q_gauge`, `ρ` invariant under
conjugation), the critical point moves along (`isCriticalT_gauge`), and by the uniqueness of l.criticalfield (i)
`U_*(γV) = γ̄U_*(V)` (`ustar_gauge`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The cell of the coarse point `b w` is `w`. -/
theorem cellT_proj_coarseZ {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (w : Pt ℤ) :
    cellT b Lc (proj Lf (coarseZ b w)) = proj Lc w := by
  have hb := YMFlow.Lib.Misc.b_pos h
  funext α
  simp only [cellT, proj, coarseZ]
  set m : ℤ := w α % ((Lc : ℕ) : ℤ) with hm
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by exact_mod_cast (Lc.pos.ne'))
  have h1 : (((((b : ℤ) * w α : ℤ) : ZMod (Lf : ℕ)).val : ℕ) : ℤ) = (b : ℤ) * m := by
    rw [ZMod.val_intCast]
    have e : (((Lf : ℕ) : ℕ) : ℤ) = (b : ℤ) * ((Lc : ℕ) : ℤ) := by rw [h]; push_cast; ring
    rw [e, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hb)]
  have h2 : ((((b : ℤ) * w α : ℤ) : ZMod (Lf : ℕ)).val : ℕ) = b * m.toNat := by
    have : ((b * m.toNat : ℕ) : ℤ) = (b : ℤ) * m := by push_cast; rw [Int.toNat_of_nonneg hm0]
    exact_mod_cast h1.trans this.symm
  rw [h2, Nat.mul_div_cancel_left _ hb]
  have e2 : ((m.toNat : ℕ) : ZMod (Lc : ℕ)) = ((m : ℤ) : ZMod (Lc : ℕ)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  rw [e2, hm, ZMod.intCast_mod]

/-- A tree link does not leave its cell. -/
theorem cellT_tgt_of_inTreeT {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) {e : Link (Torus Lf)}
    (he : inTreeT b e) : cellT b Lc e.tgt = cellT b Lc e.1 := by
  obtain ⟨x, i⟩ := e
  exact YMFlow.Lib.Taylor.cellBase_add_unit h x i ((YMFlow.Lib.Taylor.inTreeT_iff x i).1 he).1

/-- The fine gauge `γ̄ = γ ∘ ⌊·/b⌋`, constant on the cells. -/
def gbar (b : ℕ) (Lc : ℕ+) {Lf : ℕ+} (γ : Gauge (Torus Lc) N) : Gauge (Torus Lf) N :=
  fun x => γ (cellT b Lc x)

theorem gaugeAct_gbar_tree {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (γ : Gauge (Torus Lc) N)
    (U : Field (Torus Lf) (SU N)) {e : Link (Torus Lf)} (he : inTreeT b e) (hU : U e = 1) :
    gaugeAct (gbar b Lc γ) U e = 1 := by
  simp only [gaugeAct, gbar, hU, mul_one, cellT_tgt_of_inTreeT h he, mul_inv_cancel]

/-- `Q_e(γ̄U) = γ_y Q_e(U) γ_{y+e_i}⁻¹` for fine fields with links at most `a`, `4a ≤ δ₀`. -/
theorem qLocal_gauge (K : Construction N ε) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N)
    (γ : Gauge (Torus Lc) N) (U : Field (Torus Lf) (SU N)) {a : ℝ} (ha : 4 * a ≤ K.δ₀)
    (hU : ∀ e, absSU (U e) ≤ a) (f : Link (Torus Lc)) :
    K.qLocal (gaugeAct (gbar K.b Lc γ) U) f = γ f.1 * K.qLocal U f * (γ (f.1 + unit f.2))⁻¹ := by
  unfold Construction.qLocal
  set v := coarseZ K.b (liftPt f.1)
  rw [YMFlow.Lib.Torus.periodic_gaugeAct, YMFlow.Lib.Misc.translate_gaugeAct_Remainder]
  have hb1 : ∀ e, absSU (translate v (periodic Lf U) e) ≤ a := fun e => hU _
  have hP : ∀ p, absSU (hol (translate v (periodic Lf U)) p) ≤ K.δ₀ := fun p =>
    (YMFlow.Lib.Resolvent.absSU_hol_le hN _ hb1 p).trans ha
  rw [YMFlow.Lib.Torus.q_gauge K _ _ f.2 hP (fun p => by
    rw [YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Haar.absSU_conj]; exact hP p)]
  have e0 : gbar K.b Lc γ (proj Lf ((0 : Pt ℤ) + v)) = γ f.1 := by
    simp only [gbar, zero_add, v, cellT_proj_coarseZ hL, YMFlow.Lib.Torus.proj_liftPt]
  have e1 : gbar K.b Lc γ (proj Lf (coarseZ K.b (unit f.2) + v)) = γ (f.1 + unit f.2) := by
    have hc : coarseZ K.b (unit f.2) + v = coarseZ K.b (liftPt f.1 + unit f.2) := by
      funext k; simp only [v, coarseZ, Pi.add_apply]; ring
    have hp : proj Lc (liftPt f.1 + unit f.2) = f.1 + unit f.2 := by
      funext k
      simp only [proj, Pi.add_apply, Int.cast_add, liftPt, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [unit, Pi.single_apply]
      split_ifs <;> simp
    simp only [gbar, hc, cellT_proj_coarseZ hL, hp]
  simp only [e0, e1]

/-- `Φ(γ̄U, γV) = Φ(U, V)` for fine fields with links at most `a`, `4a ≤ δ₀`. -/
theorem torusPhi_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N) (γ : Gauge (Torus Lc) N) (U : Field (Torus Lf) (SU N))
    (V : Field (Torus Lc) (SU N)) {a : ℝ} (ha : 4 * a ≤ K.δ₀) (hU : ∀ e, absSU (U e) ≤ a) :
    torusPhi K W0 (gaugeAct (gbar K.b Lc γ) U) (gaugeAct γ V) = torusPhi K W0 U V := by
  unfold torusPhi
  rw [YMFlow.Lib.Critical.onTorus_gaugeAct]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [qLocal_gauge K hL hN γ U ha hU f]
  have e : gaugeAct γ V f * (γ f.1 * K.qLocal U f * (γ (f.1 + unit f.2))⁻¹)⁻¹ =
      γ f.1 * (V f * (K.qLocal U f)⁻¹) * (γ f.1)⁻¹ := by
    simp only [gaugeAct, Link.tgt]; group
  rw [e, YMFlow.Lib.Haar.rho_conj]

/-- `exp(A)(gU) = g(exp(Ad_{g⁻¹}A)U)`. -/
theorem expMul_gaugeAct {R : Type} [CommRing R] (A : Field R (Lie N)) (g : Gauge R N) (U : Field R (SU N)) :
    expMul A (gaugeAct g U) = gaugeAct g (expMul (fun e => adSU (g e.1)⁻¹ (A e)) U) := by
  funext e
  simp only [expMul, gaugeAct]
  rw [YMFlow.Lib.SUChart.expSU_adSU, inv_inv]
  group

theorem adSU_smul_atLink {R : Type} [CommRing R] [DecidableEq R] (g : Gauge R N) (s : ℝ) (e : Link R) (X : Lie N) :
    (fun e' => adSU (g e'.1)⁻¹ ((s • atLink e X) e')) = s • atLink e (adSU (g e.1)⁻¹ X) := by
  funext e'
  by_cases he : e' = e
  · subst he; simp [atLink, YMFlow.Lib.SUChart.adSU_smul]
  · simp [atLink, he, YMFlow.Lib.SUChart.adSU_zero]

/-- The gauge transform of a field of the region with links at most `r/2` by `γ̄`, `|γ| ≤ r/4`, is in the
region. -/
theorem inRegion_gauge (K : Construction N ε) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N)
    {r : ℝ} (γ : Gauge (Torus Lc) N) (U : Field (Torus Lf) (SU N)) (hU1 : ∀ e, inTreeT K.b e → U e = 1)
    (hU : ∀ e, absSU (U e) ≤ r / 2) (hγ : ∀ x, absSU (γ x) ≤ r / 4) :
    InLaplaceRegionT K r (gaugeAct (gbar K.b Lc γ) U) := by
  refine ⟨fun e he => gaugeAct_gbar_tree hL γ U he (hU1 e he), fun e _ => ?_⟩
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (gbar K.b Lc γ e.1 * U e) (gbar K.b Lc γ e.tgt)⁻¹
  have h2 := YMFlow.Lib.Resolvent.absSU_mul hN (gbar K.b Lc γ e.1) (U e)
  rw [YMFlow.Lib.Resolvent.absSU_inv] at h1
  have h3 := hγ (cellT K.b Lc e.1)
  have h4 := hγ (cellT K.b Lc e.tgt)
  simp only [gaugeAct, gbar] at h1 h2 ⊢
  linarith [hU e]

/-- **The critical point moves with the gauge.** -/
theorem isCriticalT_gauge (K : Construction N ε) (W0 : LocalAction N c Cj) {Lc Lf : ℕ+}
    (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀)
    {V : Field (Torus Lc) (SU N)}
    {U : Field (Torus Lf) (SU N)} (hU : IsCriticalT K W0 r V U) (γ : Gauge (Torus Lc) N)
    (hreg : InLaplaceRegionT K r (gaugeAct (gbar K.b Lc γ) U)) :
    IsCriticalT K W0 r (gaugeAct γ V) (gaugeAct (gbar K.b Lc γ) U) := by
  obtain ⟨hLf, ⟨hT, hF⟩, hD⟩ := hU
  refine ⟨hLf, hreg, fun e he X => ?_⟩
  set X' := adSU (gbar K.b Lc γ e.1)⁻¹ X
  have hc := hD e he X'
  have hUr : ∀ e', absSU (U e') ≤ r := fun e' => by
    by_cases ht : inTreeT K.b e'
    · rw [hT e' ht, YMFlow.Lib.SUChart.absSU_one' hN]; exact hr.le
    · exact hF e' ht
  have hev : ∀ᶠ s : ℝ in 𝓝 0, |s| * ‖X'‖ ≤ r := by
    have hct : Continuous fun s : ℝ => |s| * ‖X'‖ := continuous_abs.mul continuous_const
    exact (hct.tendsto 0).eventually (ge_mem_nhds (by simpa using hr))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hev] with s hs
  show torusPhi K W0 (expMul (s • atLink e X) (gaugeAct (gbar K.b Lc γ) U)) (gaugeAct γ V) =
    torusPhi K W0 (expMul (s • atLink e X') U) V
  rw [expMul_gaugeAct, adSU_smul_atLink]
  refine torusPhi_gauge K W0 hL hN γ _ V (a := 2 * r) (by linarith) fun e' => ?_
  have h1 := YMFlow.Lib.Resolvent.absSU_mul hN (expSU ((s • atLink e X') e')) (U e')
  have h2 := YMFlow.Lib.SUChart.absSU_expSU_le hN ((s • atLink e X') e')
  have h3 : ‖(s • atLink e X') e'‖ ≤ |s| * ‖X'‖ := by
    by_cases he' : e' = e
    · subst he'; simp [atLink, norm_smul]
    · simp [atLink, he']; positivity
  show absSU (expSU ((s • atLink e X') e') * U e') ≤ 2 * r
  linarith [hUr e']

/-- **`U_*(γV) = γ̄U_*(V)`** on a torus, for `|γ| ≤ r/4` and `V`, `γV` in the coarse ball. -/
theorem ustar_gauge {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
    (hB : CritField.Body K W0 r r') {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (hN : 0 < N)
    (hr : 0 < r) (hr8 : 8 * r ≤ K.δ₀) {UstarT : Field (Torus Lc) (SU N) → Field (Torus Lf) (SU N)}
    (hfam : IsCritFamT K W0 r r' UstarT) {V : Field (Torus Lc) (SU N)} (hV : ∀ f, absSU (V f) ≤ r')
    (γ : Gauge (Torus Lc) N) (hγV : ∀ f, absSU (gaugeAct γ V f) ≤ r') (hγ : ∀ x, absSU (γ x) ≤ r / 4) :
    UstarT (gaugeAct γ V) = gaugeAct (gbar K.b Lc γ) (UstarT V) := by
  obtain ⟨_, _, -, -, hTB, -⟩ := hB
  obtain ⟨h1, -⟩ := hTB Lc Lf hL
  have hc := hfam V hV
  have hhalf := (h1 V hV).2.1 _ hc
  exact (h1 _ hγV).1.unique (hfam _ hγV)
    (isCriticalT_gauge K W0 hL hN hr hr8 hc γ (inRegion_gauge K hL hN γ _ hc.2.1.1 hhalf hγ))

end YMFlow.M2.Proofs.FixedField.P1
