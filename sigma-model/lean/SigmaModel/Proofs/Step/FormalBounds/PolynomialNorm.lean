module

public import SigmaModel.Proofs.Step.FormalBounds.RelativeNorm
public import SigmaModel.Proofs.Step.FormalBounds.OriginWeights
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Uniform absolute bounds on the old polynomial displacement sums
(L1063–L1072, L1917, L1943, L1962)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private noncomputable def displacementRadius {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) : ℝ :=
  ∑ i, (euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2))

private theorem exp_le_polyWeight (b : ℝ) (r : Site 0 0) :
    Real.exp (b * euclNorm (toLattice r)) ≤ polyWeight b r := by
  unfold polyWeight
  rw [← LiftFlat.euclNorm_displacement]
  exact le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀
    (le_add_of_nonneg_right (ObsTorus.euclNorm_nonneg _)))

private theorem exp_radius_le {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) {a b : ℝ}
    (hab : a ≤ b) :
    Real.exp (a * displacementRadius r) ≤ ∏ i, polyWeight b (r i).1 * polyWeight b (r i).2 := by
  have hnon : 0 ≤ displacementRadius r := Finset.sum_nonneg fun _ _ =>
    add_nonneg (ObsTorus.euclNorm_nonneg _) (ObsTorus.euclNorm_nonneg _)
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hnon)).trans ?_
  rw [displacementRadius, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _)
  intro i _
  rw [mul_add, Real.exp_add]
  exact mul_le_mul (exp_le_polyWeight b _) (exp_le_polyWeight b _)
    (Real.exp_nonneg _) ((Real.exp_nonneg _).trans (exp_le_polyWeight b _))

private theorem pairWeight_nonneg (b : ℝ) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    0 ≤ pairWeight b r := by
  unfold pairWeight polyWeight
  apply add_nonneg
  · exact Finset.prod_nonneg fun i _ => by positivity
  · split_ifs <;> positivity

private theorem pairWeight_exp {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) {a b : ℝ}
    (hab : a ≤ b) : Real.exp (a * displacementRadius r) ≤ pairWeight b r := by
  refine (exp_radius_le r hab).trans ?_
  unfold pairWeight
  apply le_add_of_nonneg_right
  split_ifs <;> positivity

private theorem pairWeight_compensation {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0)
    {b : ℝ} (hb : 0 ≤ b) (hh : h = 1) :
    (∑ i, |dispInner (r i).1 (r i).2|) ≤ pairWeight b r := by
  unfold pairWeight
  rw [ite_eq_left hh]
  have he : 1 ≤ polyWeight b (1, 0) :=
    (Real.one_le_exp (mul_nonneg hb (ObsTorus.euclNorm_nonneg _))).trans (exp_le_polyWeight b _)
  exact (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) (one_le_pow₀ he)).trans
    (le_add_of_nonneg_left (Finset.prod_nonneg fun _ _ => by unfold polyWeight; positivity))

private theorem location_power (I : FormalInput G G') (a D : ℝ) (Y : G') (x : G) (h : ℕ) :
    locationFactor I a D Y x ^ h = locationFactor I a (h * D) Y x := by
  unfold locationFactor
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem location_le (I : FormalInput G G') {a D E : ℝ} (ha : 0 ≤ a) (hDE : D ≤ E)
    (Y : G') (x : G) : locationFactor I a D Y x ≤ locationFactor I a E Y x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDE ha)
    (dist_nonneg I.fine _ _))

private theorem polynomial_prod_bound (I : FormalInput G G') {a K D : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hspin : LocalVector I a id I.fineSpin K D)
    (Y : G') (o : G) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (γ : Bool × Bool × Bool) :
    TruncatedNormLe (∏ i, formalDot (I.relative o (sqMap γ (r i).1))
      (I.relative o (sqMap γ (r i).2))) (anchorWeight I.grid I.fine I.coarse a Y)
      ((8 * (64 * (K + 512 * K ^ 3) ^ 2)) ^ h * locationFactor I a (h * (6 * D)) Y o *
        Real.exp (a * D * displacementRadius r)) := by
  let A := 64 * (K + 512 * K ^ 3) ^ 2
  let b := fun i : Fin h => A * locationFactor I a (6 * D) Y o *
    Real.exp (a * D * (euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2)))
  have hb (i : Fin h) := relative_dot_bound I ha hK hD hspin Y o
    (sqMap γ (r i).1) (sqMap γ (r i).2)
  have ht := trunc_product (fun l => zero_le_one.trans
    (anchorWeight_one_le I.grid I.fine I.coarse ha Y l)) (Finset.univ : Finset (Fin h))
    (b := b) (fun i _ => by simpa only [b, A, LiftFlat.euclNorm_sqMap] using hb i)
  apply trunc_mono ht
  simp only [b, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← Real.exp_sum, ← Finset.mul_sum, location_power]
  change _ ≤ (8 * A) ^ h * locationFactor I a (h * (6 * D)) Y o *
    Real.exp (a * D * displacementRadius r)
  rw [mul_pow (8 : ℝ) A h]
  unfold displacementRadius
  ring_nf
  exact le_rfl

private theorem step_length (i : Fin 2) : euclNorm (toLattice (step 0 0 i)) = 1 := by
  rw [LocSiteSums.toLattice_step, unit_length]

private theorem neg_step_length (i : Fin 2) : euclNorm (toLattice (-step 0 0 i)) = 1 := by
  have he : toLattice (-step 0 0 i) = -toLattice (step 0 0 i) := by
    funext j
    fin_cases j <;> rfl
  rw [he, ObsTorus.euclNorm_neg, step_length]

theorem polynomial_square_bound (I : FormalInput G G') {a K D : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hspin : LocalVector I a id I.fineSpin K D) (Y : G') (o : G) :
    TruncatedNormLe (I.square o) (anchorWeight I.grid I.fine I.coarse a Y)
      (64 * (K + 512 * K ^ 3) ^ 2 * locationFactor I a (6 * D) Y o * Real.exp (2 * a * D)) := by
  let A := 64 * (K + 512 * K ^ 3) ^ 2 * locationFactor I a (6 * D) Y o * Real.exp (2 * a * D)
  have h1 (i : Fin 2) : TruncatedNormLe
      (formalDot (I.relative o (step 0 0 i)) (I.relative o (step 0 0 i)))
      (anchorWeight I.grid I.fine I.coarse a Y) A := by
    have h := relative_dot_bound I ha hK hD hspin Y o (step 0 0 i) (step 0 0 i)
    convert h using 1
    dsimp [A]
    rw [step_length]
    ring_nf
  have h2 (i : Fin 2) : TruncatedNormLe
      (formalDot (I.relative o (-step 0 0 i)) (I.relative o (-step 0 0 i)))
      (anchorWeight I.grid I.fine I.coarse a Y) A := by
    have h := relative_dot_bound I ha hK hD hspin Y o (-step 0 0 i) (-step 0 0 i)
    convert h using 1
    dsimp [A]
    rw [neg_step_length]
    ring_nf
  have h := trunc_sum (fun l =>
    zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse ha Y l))
    (Finset.univ : Finset (Fin 2)) (b := fun _ => A + A) (fun i _ => trunc_add (h1 i) (h2 i))
  apply trunc_mono (trunc_smul h (1 / 4))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  change _ ≤ A
  ring_nf
  exact le_rfl

private theorem averaged_product_bound (I : FormalInput G G') {a K D : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hD : 0 ≤ D) (hspin : LocalVector I a id I.fineSpin K D)
    (hsym : I.sym.Nonempty) (Y : G') (o : G) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) :
    TruncatedNormLe ((I.sym.card : ℝ)⁻¹ • (∑ γ ∈ I.sym, ∏ i,
      formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2))))
      (anchorWeight I.grid I.fine I.coarse a Y)
      ((8 * (64 * (K + 512 * K ^ 3) ^ 2)) ^ h * locationFactor I a (h * (6 * D)) Y o *
        Real.exp (a * D * displacementRadius r)) := by
  let T := (8 * (64 * (K + 512 * K ^ 3) ^ 2)) ^ h *
    locationFactor I a (h * (6 * D)) Y o * Real.exp (a * D * displacementRadius r)
  have hs := trunc_sum
    (fun l => zero_le_one.trans (anchorWeight_one_le I.grid I.fine I.coarse ha Y l))
    I.sym (b := fun _ => T) (fun γ _ => polynomial_prod_bound I ha hK hD hspin Y o r γ)
  apply trunc_mono (trunc_smul hs _)
  have hc : 0 < (I.sym.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsym
  rw [abs_of_nonneg (inv_nonneg.mpr hc.le), Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]

private theorem old_polynomial_bound (I : FormalInput G G') {a K D q b : ℝ}
    (ha : 0 ≤ a) (haq : a ≤ q) (hab : a * D ≤ b) (hb : 0 ≤ b)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hspin : LocalVector I a id I.fineSpin K D)
    (hsym : I.sym.Nonempty) (Y : G') (o : G) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    TruncatedNormLe (I.polyAt o r) (anchorWeight I.grid I.fine I.coarse a Y)
      (((8 * (64 * (K + 512 * K ^ 3) ^ 2)) ^ h +
          64 * (K + 512 * K ^ 3) ^ 2 * Real.exp (2 * q * D)) *
        locationFactor I a ((h + 1) * (6 * D)) Y o * pairWeight b r) := by
  let A := (8 * (64 * (K + 512 * K ^ 3) ^ 2)) ^ h
  let C := 64 * (K + 512 * K ^ 3) ^ 2 * Real.exp (2 * q * D)
  let L := locationFactor I a ((h + 1) * (6 * D)) Y o
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := locationFactor_nonneg I a _ _ _
  have hp : TruncatedNormLe
      ((I.sym.card : ℝ)⁻¹ • (∑ γ ∈ I.sym, ∏ i,
        formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2))))
      (anchorWeight I.grid I.fine I.coarse a Y) (A * L * pairWeight b r) := by
    apply trunc_mono (averaged_product_bound I ha hK hD hspin hsym Y o r)
    apply mul_le_mul _ (pairWeight_exp r hab) (Real.exp_nonneg _)
      (mul_nonneg hA hL)
    apply mul_le_mul_of_nonneg_left _ hA
    apply location_le I ha
    nlinarith
  have hs : TruncatedNormLe (I.square o) (anchorWeight I.grid I.fine I.coarse a Y) (C * L) := by
    apply trunc_mono (polynomial_square_bound I ha hK hD hspin Y o)
    dsimp [C, L]
    have hl : locationFactor I a (6 * D) Y o ≤ locationFactor I a ((h + 1) * (6 * D)) Y o :=
      location_le I ha (by nlinarith) Y o
    have he : Real.exp (2 * a * D) ≤ Real.exp (2 * q * D) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right haq hD])
    calc
      _ ≤ 64 * (K + 512 * K ^ 3) ^ 2 * locationFactor I a ((h + 1) * (6 * D)) Y o *
          Real.exp (2 * q * D) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) he (Real.exp_nonneg _)
          (mul_nonneg (by positivity) hL)
      _ = _ := by ring
  have hcomp : TruncatedNormLe
      (if h = 1 then (∑ i, dispInner (r i).1 (r i).2) • I.square o else 0)
      (anchorWeight I.grid I.fine I.coarse a Y) (C * L * pairWeight b r) := by
    split_ifs with he
    · apply trunc_mono (trunc_smul hs _)
      rw [mul_comm (C * L)]
      exact mul_le_mul_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (pairWeight_compensation r hb he))
        (mul_nonneg hC hL)
    · exact trunc_mono (trunc_zero (fun l => zero_le_one.trans
        (anchorWeight_one_le I.grid I.fine I.coarse ha Y l)))
        (mul_nonneg (mul_nonneg hC hL) (pairWeight_nonneg b r))
  unfold FormalInput.polyAt
  convert trunc_sub hp hcomp using 1
  dsimp [A, C, L]
  ring

variable {p : BoundParams}

theorem uniform_polyFamily (hc : 0 < p.c) (hl : 0 < p.l) (hB : 0 ≤ p.B)
    (hσ : ∀ k, 0 < p.σ k) (k : ℕ × ℕ) (hk : k ∈ polyOrders) :
    UniformScalar (p := p) fineSite (fun d o => formalSum fun r : Fin k.2 → Site 0 0 × Site 0 0 =>
      d.I.poly k.1 k.2 r • d.I.polyAt o r) := by
  obtain ⟨K, D, q, hK, hD, hq, hspin⟩ := uniform_fineSpin hc hl hB
  let C := (8 * (64 * (K + 512 * K ^ 3) ^ 2)) ^ k.2 +
    64 * (K + 512 * K ^ 3) ^ 2 * Real.exp (2 * q * D)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD' : 0 < D + 1 := by positivity
  refine ⟨C * p.B, (k.2 + 1) * (6 * D), min q (p.σ k / (D + 1)),
    by positivity, by positivity, lt_min hq (div_pos (hσ k) hD'), ?_⟩
  intro d a ha haq Y o
  have haq' := haq.trans (min_le_left _ _)
  have hab : a * D ≤ p.σ k := by
    linarith [(le_div_iff₀ hD').mp (haq.trans (min_le_right _ _))]
  let b := fun r : Fin k.2 → Site 0 0 × Site 0 0 => |d.I.poly k.1 k.2 r| * pairWeight (p.σ k) r
  have hbs : Summable b := summable_of_sum_le
    (fun r => mul_nonneg (abs_nonneg _) (pairWeight_nonneg _ _)) (d.box k hk)
  have hbn : (∑' r, b r) ≤ p.B := hbs.tsum_le_of_sum_le (d.box k hk)
  let L := locationFactor d.I a ((k.2 + 1) * (6 * D)) Y o
  have hL : 0 ≤ L := locationFactor_nonneg d.I a _ _ _
  have ht (r : Fin k.2 → Site 0 0 × Site 0 0) :
      TruncatedNormLe (d.I.poly k.1 k.2 r • d.I.polyAt o r)
        (anchorWeight d.I.grid d.I.fine d.I.coarse a Y) ((C * L) * b r) := by
    convert trunc_smul
      (old_polynomial_bound d.I ha haq' hab (hσ k).le hK hD
        (hspin d a ha haq') d.nonempty Y o r) _ using 1
    dsimp [b, C, L]
    ring
  apply trunc_mono (trunc_formalSum (anchorWeight_one_le d.I.grid d.I.fine d.I.coarse ha Y)
    ht (hbs.mul_left _))
  rw [tsum_mul_left]
  calc
    _ ≤ (C * L) * p.B := mul_le_mul_of_nonneg_left hbn (mul_nonneg hC hL)
    _ = _ := by dsimp [L, fineSite]; ring

end SigmaModel.FormalBoundsEstimates
