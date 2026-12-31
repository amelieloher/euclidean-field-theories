module

public import YMFlow.M456.Proofs.LocalMatrix.Geometry
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Taylor.Taylor38

/-!
# l.localmatrix: the sum of the terms `(z, X)` over the points `z` and the links `f`

`tB W Cs U e f X z` bounds the term `(z, X)` at `(e, f)` (`abs_wTerm_le_tB`): zero unless `e`, `f` are
links `τ_z(l)`, `l ∈ X`; the bound of `abs_term_le_good` if `4(diam X + 1) < L`; `2 ‖a_X‖_{C²}` otherwise.
For a fixed `X` at most `|X|²` pairs `(z, f)` contribute, so the sum over `z` and `f` is at most
`e^{c d(X)} (M₁ P ‖a_X‖_{C³} + M₂ e^{-c(L-4)/8} ‖a_X‖_{C²})` (`sum_tB_le`), `P` the weighted plaquette
sum at the initial point of `e`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow

variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

/-- The bound of the term `(z, X)` against `|X|`-independent data. -/
@[expose] def bndX (W : LocalTerms N c Cj) (Cs : ℝ) (U : Field (Torus L) (SU N)) (x : Pt (Torus L))
    (X : Finset (Link ℤ)) : ℝ :=
  if 4 * (sdiam X + 1) < (L : ℕ) then
    12 * (cNorm (W.a X) X 3).toReal * gD N ^ 3 * (Cs * (3 * ((sdiam X : ℝ) + 1) *
      (Real.exp (c / 8 * (2 * sdiam X + 1)) * plaqSum (c / 8) U x)))
  else 2 * (cNorm (W.a X) X 2).toReal

open Classical in
/-- The bound of the term `(z, X)` at `(e, f)`. -/
@[expose] def tB (W : LocalTerms N c Cj) (Cs : ℝ) (U : Field (Torus L) (SU N)) (e f : Link (Torus L))
    (X : Finset (Link ℤ)) (z : Pt (Torus L)) : ℝ :=
  if (∃ l ∈ X, YMFlow.Lib.SUChart.tau L z l = e) ∧ (∃ l ∈ X, YMFlow.Lib.SUChart.tau L z l = f) then
    bndX W Cs U e.1 X
  else 0

theorem bndX_nonneg (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) (X : Finset (Link ℤ)) : 0 ≤ bndX W Cs U x X := by
  unfold bndX
  have := plaqSum_nonneg (c / 8) U x
  have := one_le_gD N
  split_ifs <;> positivity

theorem tB_nonneg (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (e f : Link (Torus L)) (X : Finset (Link ℤ)) (z : Pt (Torus L)) : 0 ≤ tB W Cs U e f X z := by
  unfold tB
  split_ifs
  · exact bndX_nonneg W hCs U _ X
  · exact le_rfl

theorem abs_wTerm_le_tB (hT : TreeGauge.TStmt N) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Cs * absSU V) (W : LocalTerms N c Cj)
    (X : Finset (Link ℤ)) (z : Pt (Torus L)) (U : Field (Torus L) (SU N)) (e f : Link (Torus L))
    {Y Y' : Lie N} (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) :
    |wTerm W X z U e f Y Y' (transportProd U e.1 f.1)| ≤ tB W Cs U e f X z := by
  unfold tB
  split_ifs with h
  · obtain ⟨⟨l₀, h₀, rfl⟩, ⟨l₁, h₁, rfl⟩⟩ := h
    unfold bndX
    split_ifs with hL
    · exact abs_term_le_good hT hCs hlog W z U h₀ h₁ hL (by linarith [W.c_pos]) hY hY'
    · exact abs_term_le_crude W X z U _ _ hY hY' _
  · rw [not_and_or] at h
    rcases h with h | h
    · push Not at h
      rw [term_eq_zero_left W U h, abs_zero]
    · push Not at h
      rw [term_eq_zero_right W U e h, abs_zero]

open Classical in
/-- At most `|X|²` pairs `(z, f)` have `e = τ_z(l₀)`, `f = τ_z(l₁)` with `l₀, l₁ ∈ X`. -/
theorem card_pairs_le (X : Finset (Link ℤ)) (e : Link (Torus L)) :
    (Finset.univ.filter fun p : Pt (Torus L) × Link (Torus L) =>
      (∃ l ∈ X, YMFlow.Lib.SUChart.tau L p.1 l = e) ∧
        (∃ l ∈ X, YMFlow.Lib.SUChart.tau L p.1 l = p.2)).card ≤ X.card ^ 2 := by
  have hsub : (Finset.univ.filter fun p : Pt (Torus L) × Link (Torus L) =>
      (∃ l ∈ X, YMFlow.Lib.SUChart.tau L p.1 l = e) ∧
        (∃ l ∈ X, YMFlow.Lib.SUChart.tau L p.1 l = p.2)) ⊆
      (X ×ˢ X).image fun q => (e.1 - proj L q.1.1,
        YMFlow.Lib.SUChart.tau L (e.1 - proj L q.1.1) q.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨l₀, h₀, he⟩, ⟨l₁, h₁, hf⟩⟩ := hp
    rw [Finset.mem_image]
    refine ⟨(l₀, l₁), Finset.mem_product.2 ⟨h₀, h₁⟩, ?_⟩
    rw [← YMFlow.Lib.Taylor.tau_eq_iff _ _ _ he, hf]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq ?_))
  rw [Finset.card_product, sq]

open Classical in
theorem sum_tB_le_card (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (e : Link (Torus L)) (X : Finset (Link ℤ)) :
    ∑ z, ∑ f, tB W Cs U e f X z ≤ (X.card : ℝ) ^ 2 * bndX W Cs U e.1 X := by
  have h1 : ∑ z, ∑ f, tB W Cs U e f X z =
      ∑ p ∈ (Finset.univ : Finset (Pt (Torus L) × Link (Torus L))), tB W Cs U e p.2 X p.1 :=
    (Fintype.sum_prod_type' (fun z f => tB W Cs U e f X z)).symm
  rw [h1]
  unfold tB
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (bndX_nonneg W hCs U _ X)
  exact_mod_cast card_pairs_le X e

/-- `|X|² ≤ K₂(ν) e^{ν d(X)}`. -/
@[expose] def K2c (ν : ℝ) : ℝ := 64 ^ 2 * (4 * 2).factorial * Real.exp ν / ν ^ (4 * 2)

/-- `1 + d ≤ K₁(ν) e^{ν d}`. -/
@[expose] def K1c (ν : ℝ) : ℝ := (Nat.factorial 1 : ℝ) * Real.exp ν / ν ^ 1

/-- The constant of the plaquette part. -/
@[expose] def M1c (N : ℕ) (c Cs : ℝ) : ℝ := 36 * Cs * gD N ^ 3 * (K2c (c / 4) * K1c (c / 4) * Real.exp (c / 8))

/-- The constant of the part of the large sets. -/
@[expose] def M2c (c : ℝ) : ℝ := 2 * K2c (c / 2)

theorem card_sq_mul_exp_le (hc : 0 < c) (X : Finset (Link ℤ)) :
    (X.card : ℝ) ^ 2 * ((sdiam X : ℝ) + 1) * Real.exp (c / 8 * (2 * sdiam X + 1)) ≤
      (K2c (c / 4) * K1c (c / 4) * Real.exp (c / 8)) * Real.exp (c * dOrigin X) := by
  set D : ℝ := (dOrigin X : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsD : (sdiam X : ℝ) ≤ D := by simp only [D]; exact_mod_cast Lib.Graphs.dOrigin_ge_sdiam X
  have ha := YMFlow.Lib.Graphs.card_pow_le_exp (c := c / 4) (by positivity) 2 X
  have hb := YMFlow.Lib.Misc.pow_le_exp (c / 4) (by positivity) 1 D hD
  have hex : Real.exp (c / 8 * (2 * sdiam X + 1)) ≤ Real.exp (c / 8) * Real.exp (c / 4 * D) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hE : Real.exp (c / 4 * D) * Real.exp (c / 4 * D) * Real.exp (c / 4 * D) ≤ Real.exp (c * D) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hb' : (sdiam X : ℝ) + 1 ≤ K1c (c / 4) * Real.exp (c / 4 * D) := by
    unfold K1c; rw [pow_one] at hb; linarith
  have ha' : (X.card : ℝ) ^ 2 ≤ K2c (c / 4) * Real.exp (c / 4 * D) := ha
  have hK2 : 0 ≤ K2c (c / 4) := by unfold K2c; positivity
  have hK1 : 0 ≤ K1c (c / 4) := by unfold K1c; positivity
  calc (X.card : ℝ) ^ 2 * ((sdiam X : ℝ) + 1) * Real.exp (c / 8 * (2 * sdiam X + 1)) ≤
        (K2c (c / 4) * Real.exp (c / 4 * D)) * (K1c (c / 4) * Real.exp (c / 4 * D)) *
          (Real.exp (c / 8) * Real.exp (c / 4 * D)) := by gcongr
    _ = (K2c (c / 4) * K1c (c / 4) * Real.exp (c / 8)) *
          (Real.exp (c / 4 * D) * Real.exp (c / 4 * D) * Real.exp (c / 4 * D)) := by ring
    _ ≤ _ := by gcongr

theorem sq_card_bndX_le (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    (X.card : ℝ) ^ 2 * bndX W Cs U x X ≤ Real.exp (c * dOrigin X) *
      (M1c N c Cs * plaqSum (c / 8) U x * (cNorm (W.a X) X 3).toReal +
        M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) * (cNorm (W.a X) X 2).toReal) := by
  have hc := W.c_pos
  set D : ℝ := (dOrigin X : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hsD : (sdiam X : ℝ) ≤ D := by simp only [D]; exact_mod_cast Lib.Graphs.dOrigin_ge_sdiam X
  have hP := plaqSum_nonneg (c / 8) U x
  have hg := one_le_gD N
  have h3 : 0 ≤ (cNorm (W.a X) X 3).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (cNorm (W.a X) X 2).toReal := ENNReal.toReal_nonneg
  have hM1 : 0 ≤ M1c N c Cs * plaqSum (c / 8) U x * (cNorm (W.a X) X 3).toReal := by
    unfold M1c K2c K1c; positivity
  have hM2 : 0 ≤ M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) * (cNorm (W.a X) X 2).toReal := by
    unfold M2c K2c; positivity
  unfold bndX
  split_ifs with hL
  · have hab := card_sq_mul_exp_le hc X
    have hQ : 0 ≤ 36 * Cs * gD N ^ 3 * (cNorm (W.a X) X 3).toReal * plaqSum (c / 8) U x := by positivity
    calc (X.card : ℝ) ^ 2 * (12 * (cNorm (W.a X) X 3).toReal * gD N ^ 3 * (Cs * (3 * ((sdiam X : ℝ) + 1) *
          (Real.exp (c / 8 * (2 * sdiam X + 1)) * plaqSum (c / 8) U x)))) =
          (36 * Cs * gD N ^ 3 * (cNorm (W.a X) X 3).toReal * plaqSum (c / 8) U x) *
            ((X.card : ℝ) ^ 2 * ((sdiam X : ℝ) + 1) * Real.exp (c / 8 * (2 * sdiam X + 1))) := by ring
      _ ≤ (36 * Cs * gD N ^ 3 * (cNorm (W.a X) X 3).toReal * plaqSum (c / 8) U x) *
            ((K2c (c / 4) * K1c (c / 4) * Real.exp (c / 8)) * Real.exp (c * D)) :=
          mul_le_mul_of_nonneg_left hab hQ
      _ = Real.exp (c * D) * (M1c N c Cs * plaqSum (c / 8) U x * (cNorm (W.a X) X 3).toReal) := by
          unfold M1c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · have ha := YMFlow.Lib.Graphs.card_pow_le_exp (c := c / 2) (by positivity) 2 X
    have hLs : (L : ℝ) ≤ 4 * D + 4 := by
      have : ((L : ℕ) : ℝ) ≤ 4 * ((sdiam X : ℝ) + 1) := by exact_mod_cast not_lt.1 hL
      linarith
    have hE : Real.exp (c / 2 * D) ≤ Real.exp (c * D) * Real.exp (-(c * ((L : ℝ) - 4) / 8)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have hK2 : 0 ≤ K2c (c / 2) := by unfold K2c; positivity
    calc (X.card : ℝ) ^ 2 * (2 * (cNorm (W.a X) X 2).toReal) ≤
          (K2c (c / 2) * Real.exp (c / 2 * D)) * (2 * (cNorm (W.a X) X 2).toReal) :=
          mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ (K2c (c / 2) * (Real.exp (c * D) * Real.exp (-(c * ((L : ℝ) - 4) / 8)))) *
            (2 * (cNorm (W.a X) X 2).toReal) := by gcongr
      _ = Real.exp (c * D) * (M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) * (cNorm (W.a X) X 2).toReal) := by
          unfold M2c; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

theorem weight_toReal (W : LocalTerms N c Cj) (j : ℕ) :
    (Summable fun X : Finset (Link ℤ) => Real.exp (c * dOrigin X) * (cNorm (W.a X) X j).toReal) ∧
      ∑' X : Finset (Link ℤ), Real.exp (c * dOrigin X) * (cNorm (W.a X) X j).toReal ≤
        (ENNReal.ofReal (Cj j)).toReal := by
  set g : Finset (Link ℤ) → ENNReal := fun X => ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (W.a X) X j
  have hg : ∑' X, g X ≤ ENNReal.ofReal (Cj j) := W.summable j
  have hne : ∑' X, g X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg
  have he : ∀ X, (g X).toReal = Real.exp (c * dOrigin X) * (cNorm (W.a X) X j).toReal := fun X => by
    simp only [g, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ⟨?_, ?_⟩
  · simpa only [he] using ENNReal.summable_toReal hne
  · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    rw [ENNReal.tsum_toReal_eq (fun X => ENNReal.ne_top_of_tsum_ne_top hne X)] at h1
    simpa only [he] using h1

/-- The weight of a set `X` in the sum over `z` and `f`. -/
@[expose] def phiX (W : LocalTerms N c Cj) (Cs : ℝ) (U : Field (Torus L) (SU N)) (x : Pt (Torus L))
    (X : Finset (Link ℤ)) : ℝ :=
  Real.exp (c * dOrigin X) *
    (M1c N c Cs * plaqSum (c / 8) U x * (cNorm (W.a X) X 3).toReal +
      M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) * (cNorm (W.a X) X 2).toReal)

theorem sum_tB_le_phiX (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (e : Link (Torus L)) (X : Finset (Link ℤ)) : ∑ z, ∑ f, tB W Cs U e f X z ≤ phiX W Cs U e.1 X :=
  (sum_tB_le_card W hCs U e X).trans (sq_card_bndX_le W hCs U e.1 X)

theorem summable_phiX (W : LocalTerms N c Cj) (Cs : ℝ) (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) :
    Summable (phiX W Cs U x) := by
  have h3 := ((weight_toReal W 3).1.mul_left (M1c N c Cs * plaqSum (c / 8) U x))
  have h2 := ((weight_toReal W 2).1.mul_left (M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8))))
  refine (h3.add h2).congr fun X => ?_
  unfold phiX; ring

theorem tsum_phiX_le (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (x : Pt (Torus L)) :
    ∑' X, phiX W Cs U x X ≤ M1c N c Cs * plaqSum (c / 8) U x * (ENNReal.ofReal (Cj 3)).toReal +
      M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) * (ENNReal.ofReal (Cj 2)).toReal := by
  have hc := W.c_pos
  have h3 := ((weight_toReal W 3).1.mul_left (M1c N c Cs * plaqSum (c / 8) U x))
  have h2 := ((weight_toReal W 2).1.mul_left (M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8))))
  have e1 : ∑' X, phiX W Cs U x X = M1c N c Cs * plaqSum (c / 8) U x *
      ∑' X : Finset (Link ℤ), Real.exp (c * dOrigin X) * (cNorm (W.a X) X 3).toReal +
      M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) *
        ∑' X : Finset (Link ℤ), Real.exp (c * dOrigin X) * (cNorm (W.a X) X 2).toReal := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← h3.tsum_add h2]
    exact tsum_congr fun X => by unfold phiX; ring
  rw [e1]
  have hP := plaqSum_nonneg (c / 8) U x
  have hM1 : 0 ≤ M1c N c Cs * plaqSum (c / 8) U x := by
    have := one_le_gD N; unfold M1c K2c K1c; positivity
  have hM2 : 0 ≤ M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) := by unfold M2c K2c; positivity
  exact add_le_add (mul_le_mul_of_nonneg_left (weight_toReal W 3).2 hM1)
    (mul_le_mul_of_nonneg_left (weight_toReal W 2).2 hM2)

theorem tB_le_phiX (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (e f : Link (Torus L)) (X : Finset (Link ℤ)) (z : Pt (Torus L)) : tB W Cs U e f X z ≤ phiX W Cs U e.1 X := by
  refine le_trans ?_ (sum_tB_le_phiX W hCs U e X)
  refine le_trans ?_ (Finset.single_le_sum (fun z' _ => Finset.sum_nonneg fun f' _ => tB_nonneg W hCs U e f' X z')
    (Finset.mem_univ z))
  exact Finset.single_le_sum (f := fun f' => tB W Cs U e f' X z) (fun f' _ => tB_nonneg W hCs U e f' X z)
    (Finset.mem_univ f)

theorem summable_tB (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (e f : Link (Torus L)) (z : Pt (Torus L)) : Summable fun X => tB W Cs U e f X z :=
  Summable.of_nonneg_of_le (fun X => tB_nonneg W hCs U e f X z) (fun X => tB_le_phiX W hCs U e f X z)
    (summable_phiX W Cs U e.1)

/-- The sum over `f`, `z`, `X` of the bounds of the terms. -/
theorem sum_f_tB_le (W : LocalTerms N c Cj) {Cs : ℝ} (hCs : 0 ≤ Cs) (U : Field (Torus L) (SU N))
    (e : Link (Torus L)) :
    ∑ f, ∑ z, ∑' X, tB W Cs U e f X z ≤
      M1c N c Cs * plaqSum (c / 8) U e.1 * (ENNReal.ofReal (Cj 3)).toReal +
        M2c c * Real.exp (-(c * ((L : ℝ) - 4) / 8)) * (ENNReal.ofReal (Cj 2)).toReal := by
  have hS := summable_tB W hCs U e
  have e1 : ∑ f, ∑ z, ∑' X, tB W Cs U e f X z = ∑' X, ∑ f, ∑ z, tB W Cs U e f X z := by
    rw [Summable.tsum_finsetSum fun f _ => summable_sum fun z _ => hS f z]
    exact Finset.sum_congr rfl fun f _ => (Summable.tsum_finsetSum fun z _ => hS f z).symm
  rw [e1]
  refine le_trans ?_ (tsum_phiX_le W hCs U e.1)
  refine Summable.tsum_le_tsum (fun X => ?_) (summable_sum fun f _ => summable_sum fun z _ => hS f z)
    (summable_phiX W Cs U e.1)
  rw [Finset.sum_comm]
  exact sum_tB_le_phiX W hCs U e X

theorem abs_tsum_le_of {ι : Type*} {a b : ι → ℝ} (hb : Summable b) (h : ∀ i, |a i| ≤ b i) :
    |∑' i, a i| ≤ ∑' i, b i := by
  have h' : ∀ i, ‖a i‖ ≤ b i := fun i => by rw [Real.norm_eq_abs]; exact h i
  have ha : Summable fun i => ‖a i‖ := Summable.of_nonneg_of_le (fun i => norm_nonneg _) h' hb
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ha).trans (Summable.tsum_le_tsum h' ha hb)

theorem phiW_diff (W : LocalTerms N c Cj) (U : Field (Torus L) (SU N)) (e f : Link (Torus L))
    (Y Y' : Lie N) (P : SU N) :
    phiW W U (atLink e Y) (atLink f Y') - phiW W 1 (atLink e Y) (atLink f (adSU P Y')) =
      ∑ z, ∑' X, wTerm W X z U e f Y Y' P := by
  unfold phiW wTerm
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => ((summable_d2W W z _ _ _).tsum_sub (summable_d2W W z _ _ _)).symm

/-- The Hessian of `W` at `U` against the transported Hessian at `1`, at the links `e`, `f`. -/
theorem abs_phiW_diff_le (hT : TreeGauge.TStmt N) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Cs * absSU V) (W : LocalTerms N c Cj)
    (U : Field (Torus L) (SU N)) (e f : Link (Torus L)) {Y Y' : Lie N} (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) :
    |phiW W U (atLink e Y) (atLink f Y') -
        phiW W 1 (atLink e Y) (atLink f (adSU (transportProd U e.1 f.1) Y'))| ≤
      ∑ z, ∑' X, tB W Cs U e f X z := by
  rw [phiW_diff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  exact abs_tsum_le_of (summable_tB W hCs U e f z) fun X => abs_wTerm_le_tB hT hCs hlog W X z U e f hY hY'

end YMFlow.M456.Proofs.LocalMatrix
