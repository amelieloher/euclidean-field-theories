module

public import SigmaModel.Statements.Bg.Oper.TraceClass

/-!
# Spectral traces with bounded insertions

Real and complex power sums (L7115–L7119, L7163–L7170), weighted Hilbert–Schmidt
operators and half-power pairings (L6225–L6233, L7813–L7818), and the absolutely
summable two-insertion expansion and cyclic identity (L7813–L7818).
-/

public section

open scoped InnerProductSpace lp

namespace SigmaModel.Bg

open TraceClass

private theorem summableEigenvalueRpow {ι : Type*} {ev : ι → ℝ} {R a : ℝ}
    (hlo : ∀ i, 0 ≤ ev i) (hhi : ∀ i, ev i ≤ R) (hs : Summable (fun i => ev i ^ 2))
    (ha : 2 ≤ a) : Summable (fun i => ev i ^ a) := by
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hlo i) _) ?_
    (hs.mul_left ((max 1 R) ^ (a - 2)))
  intro i
  calc
    ev i ^ a = ev i ^ (a - 2) * ev i ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_of_nonneg (hlo i) (by linarith) (by norm_num)]
      norm_num
    _ ≤ (max 1 R) ^ (a - 2) * ev i ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hlo i) ((hhi i).trans (le_max_right _ _)) (by linarith))
        (sq_nonneg _)

private theorem normComplexWeight {r : ℝ} {z : ℂ} (hr : 0 ≤ r) (hz : 0 < z.re) :
    ‖complexWeight r z‖ = r ^ z.re := by
  rcases hr.eq_or_lt with h | h
  · simp [← h, complexWeight, Real.zero_rpow hz.ne']
  · simpa [complexWeight, h.ne'] using Complex.norm_cpow_eq_rpow_re_of_pos h z

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem normBasisDiagonal (e : HilbertBasis ι ℂ E) (U : E →L[ℂ] E) (i : ι) :
    ‖⟪e i, U (e i)⟫_ℂ‖ ≤ ‖U‖ := by
  calc
    ‖⟪e i, U (e i)⟫_ℂ‖ ≤ ‖e i‖ * ‖U (e i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖U‖ := by simpa [e.orthonormal.norm_eq_one i] using U.le_opNorm (e i)

theorem TraceRealPowers.proof : TraceRealPowers.Stmt := by
  intro E _ _ _ A ι e ev P he hp hs a ha
  have hsum := summableEigenvalueRpow (fun i => (he i).1.1) (fun i => (he i).1.2) hs ha
  refine ⟨hsum, ?_⟩
  rw [traceInBasis, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [(hp a (by linarith)).2 i, inner_smul_right_eq_smul]
  simp [inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one i, Complex.real_smul]

theorem TraceComplexPowers.proof : TraceComplexPowers.Stmt := by
  intro E _ _ _ A ι e ev he hs U z hz
  dsimp only
  have hsum := summableEigenvalueRpow (fun i => (he i).1.1) (fun i => (he i).1.2) hs hz
  have hbound (i : ι) :
      ‖complexWeight (ev i) z * ⟪e i, U (e i)⟫_ℂ‖ ≤ ‖U‖ * ev i ^ z.re := by
    rw [norm_mul, normComplexWeight (he i).1.1 (by linarith), mul_comm ‖U‖]
    exact mul_le_mul_of_nonneg_left (normBasisDiagonal e U i) (Real.rpow_nonneg (he i).1.1 _)
  have hmajor := hsum.mul_left ‖U‖
  have habs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hmajor
  refine ⟨habs.of_norm, (norm_tsum_le_tsum_norm habs).trans ?_⟩
  rw [← tsum_mul_left]
  exact habs.tsum_le_tsum hbound hmajor

omit [CompleteSpace E] in
private theorem basisParseval (e : HilbertBasis ι ℂ E) (x : E) :
    Summable (fun j => ‖⟪e j, x⟫_ℂ‖ ^ 2) ∧
      (∑' j, ‖⟪e j, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  refine ⟨?_, ?_⟩
  · simpa [e.repr_apply_apply, Real.rpow_two] using (lp.memℓp (e.repr x)).summable hpos
  · simpa [e.repr_apply_apply, Real.rpow_two] using (lp.norm_rpow_eq_tsum hpos (e.repr x)).symm

private theorem innerPowerLeft (e : HilbertBasis ι ℂ E) {ev : ι → ℝ}
    {P : ℝ → E →L[ℂ] E} (hp : IsPowers e ev P) {a : ℝ} (ha : 0 ≤ a) (i : ι) (x : E) :
    ⟪e i, P a x⟫_ℂ = (ev i ^ a : ℝ) * ⟪e i, x⟫_ℂ := by
  rw [← (P a).adjoint_inner_left, (hp a ha).1.isSelfAdjoint.adjoint_eq, (hp a ha).2 i,
    inner_smul_left_eq_smul, Complex.real_smul]

private theorem weightedCoefficient (e : HilbertBasis ι ℂ E) {ev : ι → ℝ}
    {P : ℝ → E →L[ℂ] E} (hp : IsPowers e ev P) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (B : E →L[ℂ] E) (i j : ι) :
    ⟪e j, (P b * B * P c) (e i)⟫_ℂ =
      (ev j ^ b : ℝ) * (ev i ^ c : ℝ) * ⟪e j, B (e i)⟫_ℂ := by
  simp only [mul_apply_eq_comp, innerPowerLeft e hp hb, (hp c hc).2,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, inner_smul_right, mul_assoc]
  exact mul_left_comm _ _ _

omit [CompleteSpace E] in
private theorem summableWeightedColumn (e : HilbertBasis ι ℂ E) (B : E →L[ℂ] E)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Summable (fun ij : ι × ι => w ij.1 * ‖⟪e ij.2, B (e ij.1)⟫_ℂ‖ ^ 2) := by
  refine (summable_prod_of_nonneg (fun ij => mul_nonneg (hw ij.1) (sq_nonneg _))).2
    ⟨fun i => (basisParseval e (B (e i))).1.mul_left (w i), ?_⟩
  have hcol (i : ι) : (∑' j, ‖⟪e j, B (e i)⟫_ℂ‖ ^ 2) = ‖B (e i)‖ ^ 2 :=
    (basisParseval e (B (e i))).2
  simp_rw [tsum_mul_left, hcol]
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) ?_
    (hs.mul_right (‖B‖ ^ 2))
  intro i
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [e.orthonormal.norm_eq_one i] using B.le_opNorm (e i)

private theorem summableWeightedRow (e : HilbertBasis ι ℂ E) (B : E →L[ℂ] E)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    Summable (fun ij : ι × ι => w ij.2 * ‖⟪e ij.2, B (e ij.1)⟫_ℂ‖ ^ 2) := by
  have h := ((Equiv.prodComm ι ι).summable_iff).2 (summableWeightedColumn e B.adjoint hw hs)
  refine h.congr fun ij => ?_
  change w ij.2 * ‖⟪e ij.1, B.adjoint (e ij.2)⟫_ℂ‖ ^ 2 = _
  rw [B.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply, norm_star]

private theorem rpowMulLeAdd {x y b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    x ^ b * y ^ c ≤ x ^ (b + c) + y ^ (b + c) := by
  rcases le_total x y with h | h
  · calc
      x ^ b * y ^ c ≤ y ^ b * y ^ c :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h hb) (Real.rpow_nonneg hy _)
      _ ≤ x ^ (b + c) + y ^ (b + c) := by
        rw [← Real.rpow_add_of_nonneg hy hb hc]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
  · calc
      x ^ b * y ^ c ≤ x ^ b * x ^ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy h hc) (Real.rpow_nonneg hx _)
      _ ≤ x ^ (b + c) + y ^ (b + c) := by
        rw [← Real.rpow_add_of_nonneg hx hb hc]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

omit [CompleteSpace E] in
private theorem summableSquaredMatrix (e : HilbertBasis ι ℂ E) (B : E →L[ℂ] E) :
    Summable (fun ij : ι × ι => ‖⟪e ij.2, B (e ij.1)⟫_ℂ‖ ^ 2) ↔
      Summable (fun i => ‖B (e i)‖ ^ 2) := by
  rw [summable_prod_of_nonneg (fun ij => sq_nonneg ‖⟪e ij.2, B (e ij.1)⟫_ℂ‖)]
  simp_rw [fun i => (basisParseval e (B (e i))).2]
  exact and_iff_right (fun i => (basisParseval e (B (e i))).1)

private theorem rpowSquare {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (r ^ a) ^ (2 : ℕ) = r ^ (2 * a) := by
  rw [mul_comm, Real.rpow_mul hr, Real.rpow_two]

private theorem normWeightedCoefficient (e : HilbertBasis ι ℂ E) {ev : ι → ℝ}
    {P : ℝ → E →L[ℂ] E} (hp : IsPowers e ev P) (he : ∀ i, 0 ≤ ev i)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (B : E →L[ℂ] E) (i j : ι) :
    ‖⟪e j, (P b * B * P c) (e i)⟫_ℂ‖ ^ 2 =
      ev j ^ (2 * b) * ev i ^ (2 * c) * ‖⟪e j, B (e i)⟫_ℂ‖ ^ 2 := by
  simp only [weightedCoefficient e hp hb hc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (he _) _), mul_pow, rpowSquare (he _)]

theorem TraceWeightedHS.proof : TraceWeightedHS.Stmt := by
  intro E _ _ _ A ι e ev P he hp hs b c B hb hc hbc
  have hlo (i : ι) : 0 ≤ ev i := (he i).1.1
  let w : ι → ℝ := fun i => ev i ^ (2 * b + 2 * c)
  have hw (i : ι) : 0 ≤ w i := Real.rpow_nonneg (hlo i) _
  have hsum : Summable w :=
    summableEigenvalueRpow hlo (fun i => (he i).1.2) hs (by linarith)
  apply (summableSquaredMatrix e (P b * B * P c)).1
  refine Summable.of_nonneg_of_le (fun ij => sq_nonneg _) ?_
    ((summableWeightedRow e B hw hsum).add (summableWeightedColumn e B hw hsum))
  intro ⟨i, j⟩
  simp only [normWeightedCoefficient e hp hlo hb hc, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (rpowMulLeAdd (hlo j) (hlo i) (by positivity) (by positivity)) (sq_nonneg _)

omit [CompleteSpace E] in
private theorem squareSummableInner {f g : ι → E} (hf : Summable (fun i => ‖f i‖ ^ 2))
    (hg : Summable (fun i => ‖g i‖ ^ 2)) :
    Summable (fun i => ⟪f i, g i⟫_ℂ) ∧
      ‖∑' i, ⟪f i, g i⟫_ℂ‖ ^ 2 ≤ (∑' i, ‖f i‖ ^ 2) * ∑' i, ‖g i‖ ^ 2 := by
  let F : lp (fun _ : ι => E) 2 := ⟨f, memℓp_gen (by simpa [Real.rpow_two] using hf)⟩
  let G : lp (fun _ : ι => E) 2 := ⟨g, memℓp_gen (by simpa [Real.rpow_two] using hg)⟩
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  have hnorm (u : lp (fun _ : ι => E) 2) : ‖u‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum hpos u
  refine ⟨lp.summable_inner F G, ?_⟩
  change ‖⟪F, G⟫_ℂ‖ ^ 2 ≤ (∑' i, ‖F i‖ ^ 2) * ∑' i, ‖G i‖ ^ 2
  rw [← hnorm F, ← hnorm G, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

private theorem halfPowerDiagonal (e : HilbertBasis ι ℂ E) {ev : ι → ℝ}
    {P : ℝ → E →L[ℂ] E} (hp : IsPowers e ev P) (he : ∀ i, 0 ≤ ev i)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (B : E →L[ℂ] E) (i : ι) :
    ⟪e i, (P (a + b + c) * B) (e i)⟫_ℂ = ⟪P a (e i), (P b * B * P c) (e i)⟫_ℂ := by
  rw [mul_apply_eq_comp, innerPowerLeft e hp (by positivity),
    Real.rpow_add_of_nonneg (he i) (add_nonneg ha hb) hc,
    Real.rpow_add_of_nonneg (he i) ha hb, (hp a ha).2 i, inner_smul_left_eq_smul,
    Complex.real_smul, weightedCoefficient e hp hb hc]
  push_cast
  ring

theorem TraceHalfPowers.proof : TraceHalfPowers.Stmt := by
  intro E _ _ _ A ι e ev P he hp hs a b c B ha hb hc hbc
  dsimp only
  have ha₀ : 0 ≤ a := by linarith
  have hlo (i : ι) : 0 ≤ ev i := (he i).1.1
  have hP : Summable (fun i => ‖P a (e i)‖ ^ 2) := by
    simpa only [(hp a ha₀).2, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hlo _) _),
      e.orthonormal.norm_eq_one, mul_one, rpowSquare (hlo _)] using
      summableEigenvalueRpow hlo (fun i => (he i).1.2) hs (a := 2 * a) (by linarith)
  have hQ := TraceWeightedHS.proof E A ι e ev P he hp hs b c B hb hc hbc
  have hpair := squareSummableInner hP hQ
  have hdiag := halfPowerDiagonal e hp hlo ha₀ hb hc B
  have htrace : traceInBasis e (P (a + b + c) * B) = hsPair e (P a) (P b * B * P c) :=
    tsum_congr hdiag
  exact ⟨hP, hQ, hpair.1, hpair.1.congr (fun i => (hdiag i).symm), htrace,
    htrace ▸ hpair.2⟩

private theorem weightedPairCoefficient (e : HilbertBasis ι ℂ E) {ev : ι → ℝ}
    {P : ℝ → E →L[ℂ] E} (hp : IsPowers e ev P) (he : ∀ i, 0 ≤ ev i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (M N : E →L[ℂ] E) (i j : ι) :
    ⟪(P (b / 2) * M * P (a / 2)) (e i), e j⟫_ℂ *
      ⟪e j, (P (b / 2) * N * P (a / 2)) (e i)⟫_ℂ = twoInsertion e ev a b M N (i, j) := by
  have ha₂ : 0 ≤ a / 2 := by positivity
  have hb₂ : 0 ≤ b / 2 := by positivity
  have hpow (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t / 2) :
      r ^ t = r ^ (t / 2) * r ^ (t / 2) := by
    rw [← Real.rpow_add_of_nonneg hr ht ht]
    congr 1
    ring
  rw [← inner_conj_symm ((P (b / 2) * M * P (a / 2)) (e i)) (e j)]
  simp only [weightedCoefficient e hp hb₂ ha₂, twoInsertion, Complex.star_def, map_mul,
    Complex.conj_ofReal, hpow (ev i) a (he i) ha₂, hpow (ev j) b (he j) hb₂]
  push_cast
  ring

private theorem twoInsertionDiagonal (e : HilbertBasis ι ℂ E) {ev : ι → ℝ}
    {P : ℝ → E →L[ℂ] E} (hp : IsPowers e ev P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (M N : E →L[ℂ] E) (i : ι) :
    ⟪e i, (P a * M.adjoint * P b * N) (e i)⟫_ℂ =
      ∑' j, twoInsertion e ev a b M N (i, j) := by
  simp only [mul_apply_eq_comp, innerPowerLeft e hp ha, M.adjoint_inner_right]
  rw [← e.tsum_inner_mul_inner (M (e i)) (P b (N (e i))), ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [innerPowerLeft e hp hb, twoInsertion, Complex.star_def, inner_conj_symm]
  ring

theorem TraceInsertionPairing.proof : TraceInsertionPairing.Stmt := by
  intro E _ _ _ A ι e ev P he hp hs a b M N ha hb hab
  dsimp only
  let B := fun Q => P (b / 2) * Q * P (a / 2)
  have hB (Q : E →L[ℂ] E) : Summable (fun i => ‖B Q (e i)‖ ^ 2) :=
    TraceWeightedHS.proof E A ι e ev P he hp hs (b / 2) (a / 2) Q
      (by positivity) (by positivity) (by linarith)
  have hpair := squareSummableInner (hB M) (hB N)
  have htrace : traceInBasis e (P a * M.adjoint * P b * N) = hsPair e (B M) (B N) := by
    refine tsum_congr fun i => ?_
    rw [twoInsertionDiagonal e hp ha hb, ← e.tsum_inner_mul_inner (B M (e i)) (B N (e i))]
    exact tsum_congr fun j => (weightedPairCoefficient e hp (fun k => (he k).1.1)
      ha hb M N i j).symm
  exact ⟨hB M, hB N, hpair.1, htrace, htrace ▸ hpair.2⟩

theorem TraceTwoInsertion.proof : TraceTwoInsertion.Stmt := by
  intro E _ _ _ A ι e ev P he hp hs a b M N ha hb hab
  dsimp only
  let B := fun Q => P (b / 2) * Q * P (a / 2)
  have hpair := TraceInsertionPairing.proof E A ι e ev P he hp hs a b M N ha hb hab
  have hM := (summableSquaredMatrix e (B M)).2 hpair.1
  have hN := (summableSquaredMatrix e (B N)).2 hpair.2.1
  have hdouble : Summable (twoInsertion e ev a b M N) := by
    refine (squareSummableInner hM hN).1.congr ?_
    intro ⟨i, j⟩
    change ⟪⟪e j, B M (e i)⟫_ℂ, ⟪e j, B N (e i)⟫_ℂ⟫_ℂ = _
    rw [RCLike.inner_apply', inner_conj_symm]
    exact weightedPairCoefficient e hp (fun k => (he k).1.1) ha hb M N i j
  have hdiag := twoInsertionDiagonal e hp ha hb M N
  exact ⟨hdouble.prod.congr (fun i => (hdiag i).symm), hdouble,
    (tsum_congr hdiag).trans hdouble.tsum_prod.symm⟩

theorem TraceInsertionCyclicity.proof : TraceInsertionCyclicity.Stmt := by
  intro E _ _ _ A ι e ev P he hp hs a b M N ha hb hab
  dsimp only
  have h₁ := (TraceTwoInsertion.proof E A ι e ev P he hp hs a b M N ha hb hab).2.2
  have h₂ := (TraceTwoInsertion.proof E A ι e ev P he hp hs b a N.adjoint M.adjoint hb ha
    (by linarith)).2.2
  rw [ContinuousLinearMap.adjoint_adjoint] at h₂
  rw [h₁, h₂, ← (Equiv.prodComm ι ι).tsum_eq (twoInsertion e ev b a N.adjoint M.adjoint)]
  refine tsum_congr fun ⟨i, j⟩ => ?_
  simp only [twoInsertion, Equiv.prodComm_apply, Prod.swap, ContinuousLinearMap.adjoint_inner_right,
    Complex.star_def, inner_conj_symm]
  ring

end SigmaModel.Bg
