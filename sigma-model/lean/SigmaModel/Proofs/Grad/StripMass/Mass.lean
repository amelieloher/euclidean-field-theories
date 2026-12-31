module

public import SigmaModel.Proofs.Grad.StripMass.Input
public import SigmaModel.Proofs.Pred.Divergence.Strip
public import SigmaModel.Proofs.Pred.Distance.CutGeometry
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry

/-!
# `GradStripMass`
The mass of the transported weights before the diagonal addition (P2:L3276–3277). The row mass
of `L⁻² Pᵀ W P` is a column sum of the prediction against the row masses of `W`. Row masses
differ from one only near the fine cuts, and the column sum differs from `L²` by the comparison
with the reference grid, whose column sums are exactly `L²`.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

namespace GradStripMass

open GradStripFold

/-- A sum over the fine sites of a function of the parent block, with a bound that depends
only on the block size. -/
theorem tsum_liftIndex_le (g : Grid) (hg : g.Legal) {c : ℝ} (hc : 0 < c) (Y : Lattice) :
    ∑' x : Lattice, Real.exp (-c * stepNorm (g.liftIndex x - Y)) ≤
      (4 * g.L + 5 : ℕ) ^ 2 * ∑' t : Lattice, Real.exp (-c * stepNorm t) := by
  refine Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun F => ?_
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := g.liftIndex) (t := F.image g.liftIndex)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hcard (X : Lattice) : (F.filter fun x => g.liftIndex x = X).card ≤ (4 * g.L + 5) ^ 2 := by
    rcases (F.filter fun x => g.liftIndex x = X).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
    · simp [h]
    let box : Finset Lattice := Fintype.piFinset fun j =>
      Finset.Icc (x0 j - (2 * g.L + 2 : ℕ)) (x0 j + (2 * g.L + 2 : ℕ))
    have hsub : (F.filter fun x => g.liftIndex x = X) ⊆ box := by
      intro x hx
      have h := (Pred.Distance.liftIndex_bounds g hg x x0).2
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx0).2, sub_self] at h
      have h0 : stepNorm (0 : Lattice) = 0 := by simp [stepNorm]
      rw [h0, Nat.cast_zero, zero_add] at h
      have hn : stepNorm (x - x0) ≤ 2 * g.L + 2 := by
        have : (stepNorm (x - x0) : ℝ) ≤ ((2 * g.L + 2 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
      have hj : ((x - x0) j).natAbs ≤ 2 * g.L + 2 := by
        refine le_trans ?_ hn
        unfold stepNorm
        fin_cases j
        · exact Nat.le_add_right _ _
        · exact Nat.le_add_left _ _
      rw [Pi.sub_apply] at hj
      omega
    refine (Finset.card_le_card hsub).trans_eq ?_
    have hI (j : Fin 2) : (Finset.Icc (x0 j - (2 * g.L + 2 : ℕ))
        (x0 j + (2 * g.L + 2 : ℕ))).card = 4 * g.L + 5 := by
      rw [Int.card_Icc]
      omega
    rw [Fintype.card_piFinset, Finset.prod_congr rfl (fun j _ => hI j), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hsum : Summable (fun X : Lattice => Real.exp (-c * stepNorm (X - Y))) :=
    (Pred.Distance.exp_steps_translate hc Y).1.congr fun X => by
      rw [← neg_sub, ObsLoads.stepNorm_neg]
  have htot : (∑' X : Lattice, Real.exp (-c * stepNorm (X - Y))) =
      ∑' t : Lattice, Real.exp (-c * stepNorm t) :=
    (Equiv.subRight Y).tsum_eq (fun t => Real.exp (-c * stepNorm t))
  have hle (X : Lattice) :
      (∑ x ∈ F.filter fun x => g.liftIndex x = X, Real.exp (-c * stepNorm (g.liftIndex x - Y))) ≤
        (4 * g.L + 5 : ℕ) ^ 2 * Real.exp (-c * stepNorm (X - Y)) := by
    rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-c * stepNorm (X - Y)))
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact_mod_cast hcard X
  refine (Finset.sum_le_sum fun X _ => hle X).trans ?_
  rw [← Finset.mul_sum, ← htot]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le) (by positivity)

/-- The column sums of the prediction of a regular grid with covariant prediction are `L²`. -/
theorem reference_column_sum {L : ℕ} [NeZero L] (P : Lattice → Lattice → ℝ)
    (hshift : ∀ x Y z, P (x + L • z) (Y + z) = P x Y)
    (hrow : ∀ x, HasSum (P x) 1) (Y : Lattice) (hs : Summable (fun x => P x Y)) :
    ∑' x, P x Y = (L : ℝ) ^ 2 := by
  have h1 (x Y z : Lattice) : P (x + L • z) (Y + (1 : ℕ) • z) = P x Y := by
    rw [one_smul]
    exact hshift x Y z
  have hi (i : Site L L) :
      ∑' x : {x : Lattice // (Periods.square L L).proj x = i}, P x.val Y = 1 := by
    rw [column_fibre (R := L) (M := 1) P h1 i Y]
    have hall (v : Lattice) : (Periods.square 1 1).proj v = (Periods.square 1 1).proj Y :=
      Subsingleton.elim (α := ZMod 1 × ZMod 1) _ _
    change (∑' v : {v : Lattice // (Periods.square 1 1).proj v = (Periods.square 1 1).proj Y},
      P ((Periods.square L L).lift i) v.val) = 1
    rw [← (hrow ((Periods.square L L).lift i)).tsum_eq]
    exact (Equiv.subtypeUnivEquiv hall).tsum_eq (P ((Periods.square L L).lift i))
  rw [tsum_fibres (R := L) hs, Finset.sum_congr rfl fun i _ => hi i]
  have hc : Fintype.card (Site L L) = L * L := by
    change Fintype.card (ZMod L × ZMod L) = L * L
    rw [Fintype.card_prod, ZMod.card]
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_one, sq, Nat.cast_mul]

/-- The fine cut weight is bounded by the coarse cut weight of a nearby output site. -/
theorem cutWeight_parent (g : Grid) (hg : g.Legal) (x Y : Lattice) :
    gradCutWeight g.fine x ≤
      (2 + (stepNorm (g.liftIndex x - Y) : ℝ)) * gradCutWeight g.coarse Y := by
  let p := (Periods.square g.fine g.fine).proj x
  let q := (Periods.square g.coarse g.coarse).proj Y
  let n := stepNorm (g.liftIndex x - Y)
  have h1 : cutDistance q ≤ cutDistance (g.index p) + n := by
    refine (CutDiv.cutDistance_le q (g.index p)).trans (Nat.add_le_add_left ?_ _)
    rw [← Pred.Distance.liftIndex_proj g x]
    exact CutDiv.proj_distance g.coarse Y (g.liftIndex x)
  have h2 : (cutDistance (g.index p) : ℝ) ≤ cutDistance p + 1 := by
    have h := Pred.Distance.cutDistance_lower g hg p
    have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by have := hg.2.1; omega)
    have hd : (0 : ℝ) ≤ cutDistance p := Nat.cast_nonneg _
    by_contra hc
    have hc' := not_le.mp hc
    have : (cutDistance (g.index p) : ℝ) - 1 ≤
        (g.L : ℝ) * ((cutDistance (g.index p) : ℝ) - 1) :=
      le_mul_of_one_le_left (by linarith) hL
    linarith
  have h3 : 1 + (cutDistance q : ℝ) ≤ (2 + (n : ℝ)) * (1 + (cutDistance p : ℝ)) := by
    have h1' : (cutDistance q : ℝ) ≤ cutDistance (g.index p) + n := by exact_mod_cast h1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ cutDistance p := Nat.cast_nonneg _
    nlinarith [mul_nonneg hn hd]
  have hm : (0 : ℝ) < 2 + (n : ℝ) := by positivity
  have hq : (0 : ℝ) < 1 + (cutDistance q : ℝ) := by positivity
  have h4 := Real.rpow_le_rpow_of_nonpos (div_pos hq hm)
    (show (1 + (cutDistance q : ℝ)) / (2 + (n : ℝ)) ≤ 1 + (cutDistance p : ℝ) by
      rw [div_le_iff₀ hm, mul_comm]
      exact h3) (show (-(1/2 : ℝ)) ≤ 0 by norm_num)
  have h5 : (2 + (n : ℝ)) ^ (1/2 : ℝ) ≤ 2 + (n : ℝ) := by
    refine (Real.rpow_le_rpow_of_exponent_le ?_ (by norm_num : (1/2 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  change (1 + (cutDistance p : ℝ)) ^ (-(1/2 : ℝ)) ≤
    (2 + (n : ℝ)) * (1 + (cutDistance q : ℝ)) ^ (-(1/2 : ℝ))
  refine h4.trans ?_
  rw [Real.div_rpow hq.le hm.le, Real.rpow_neg hm.le, div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hq.le _)

/-- A polynomial factor is absorbed by half of the exponential rate. -/
theorem linear_exp_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (2 + t) * Real.exp (-a * t) ≤ (2 + 2 / a) * Real.exp (-(a / 2) * t) := by
  have h1 : 2 + t ≤ (2 + 2 / a) * Real.exp (a / 2 * t) := by
    have h2 := Real.add_one_le_exp (a / 2 * t)
    have h3 : 2 + t ≤ (2 + 2 / a) * (a / 2 * t + 1) := by
      have : (2 + 2 / a) * (a / 2 * t + 1) = a * t + t + 2 + 2 / a := by
        field_simp
        ring
      have := mul_nonneg ha.le ht
      have := div_pos two_pos ha
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Exponential decay from the cut at a block scale is stronger than the cut weight. -/
theorem exp_cut_le {α : ℝ} (hα : 0 < α) {L : ℕ} (hL : 0 < L) (d : ℕ) :
    Real.exp (-α * d / L) ≤ max 1 (L / α) * (1 + (d : ℝ)) ^ (-(1/2 : ℝ)) := by
  let M := max 1 ((L : ℝ) / α)
  have hM : 1 ≤ M := le_max_left _ _
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h1 : 1 + (d : ℝ) ≤ M * Real.exp (α * d / L) := by
    have h2 := Real.add_one_le_exp (α * d / L)
    have h3 : (d : ℝ) ≤ M * (α * d / L) := by
      have h4 : (L : ℝ) / α * (α * d / L) = d := by
        field_simp
      exact h4.symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ M by linarith)
    rw [mul_add, mul_one] at h5
    linarith
  have h6 : (1 + (d : ℝ))⁻¹ ≤ (1 + (d : ℝ)) ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h6 (show 0 ≤ M by linarith))
  rw [neg_mul, neg_div, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h1

variable {g gb : Grid} {φ : ℝ → ℝ} {K Kb C Cb W Wb : Lattice → Lattice → ℝ}
  {a B A D α rate aW BW Bp s : ℝ}

/-- The row mass of the incoming weight differs from one only near the fine cuts. -/
theorem row_mass_near (ha : 0 < a) (haW : 0 < aW) (hs : 0 < s)
    (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s) (x : Lattice) :
    |rowMass (planeFold g.fine W) ((Periods.square g.fine g.fine).proj x) - 1| ≤
      (∑' t : Lattice, Real.exp (-s * stepNorm t)) * gradCutWeight g.fine x := by
  have hcut := cut_data ha hs haW h
  have hnear := weight_near h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := h
  have hr : rowMass (planeFold g.fine W) ((Periods.square g.fine g.fine).proj x) =
      ∑' w, W x w := by
    rw [tsum_fibres (R := g.fine) (hcut.summable_weight x)]
    exact Finset.sum_congr rfl fun j _ => Pred.Distance.planeFold_at W hcut.periodic x j
  have hd := (hcut.summable_weight x).hasSum.sub (hsum x)
  have he := Pred.Distance.exp_steps_translate hs x
  have hb (y : Lattice) : ‖W x y - Wb x y‖ ≤
      gradCutWeight g.fine x * Real.exp (-s * stepNorm (x - y)) := hnear x y
  have h' := tsum_of_norm_bounded (he.1.mul_left (gradCutWeight g.fine x)).hasSum hb
  rw [hd.tsum_eq, tsum_mul_left, he.2, mul_comm, Real.norm_eq_abs] at h'
  rwa [hr]

/-- The row mass of the pushed weight is a sum over the plane of one column of the
prediction. -/
theorem rowMass_push (ha : 0 < a) (haW : 0 < aW) (hs : 0 < s)
    (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s) (Y : Lattice) :
    rowMass (pushWeight g.L (g.P φ (planeFold g.fine K)) (planeFold g.fine W))
        ((Periods.square g.coarse g.coarse).proj Y) =
      (g.L : ℝ)⁻¹ ^ 2 * ∑' x, g.liftP φ C x Y *
        rowMass (planeFold g.fine W) ((Periods.square g.fine g.fine).proj x) := by
  have hcut := cut_data ha hs haW h
  obtain ⟨-, -, -, -, hg, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hrow, -, -, hP⟩ := hg
  let T := Periods.square g.fine g.fine
  let U := Periods.square g.coarse g.coarse
  have hProw (i : g.X) : ∑ j, g.P φ (planeFold g.fine K) i j = 1 := by
    rw [← hP]
    have h := (hrow (T.lift i)).tsum_eq
    rw [tsum_fibres (R := g.coarse) (hrow (T.lift i)).summable] at h
    exact h
  have hsum := tsum_column_mul (g.liftP φ C) hcut.shift Y (hcut.summable_column Y)
    (fun i => rowMass (planeFold g.fine W) i)
  rw [hP] at hsum
  rw [hsum]
  have hmat (P : Matrix g.X g.Y ℝ) (V : Matrix g.X g.X ℝ) (hr : ∀ i, ∑ j, P i j = 1)
      (z : g.Y) : rowMass (pushWeight g.L P V) z =
        (g.L : ℝ)⁻¹ ^ 2 * ∑ i, P i z * rowMass V i := by
    have h1 : ∑ j, (Pᵀ * V * P) z j = ∑ i, P i z * rowMass V i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hr, mul_one]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    unfold rowMass pushWeight
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [h1]
    rfl
  exact hmat _ _ hProw _

/-- The column sum of the prediction of the cut grid is close to `L²`. -/
theorem column_sum_near (ha : 0 < a) (haW : 0 < aW) (hs : 0 < s) (hBp : 0 < Bp)
    (h : GradStripInput g gb φ K Kb C Cb W Wb a B A D α rate aW BW Bp s) (Y : Lattice) :
    |(∑' x, g.liftP φ C x Y) - (g.L : ℝ) ^ 2| ≤
      Bp * Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L) *
        ((4 * g.L + 5 : ℕ) ^ 2 * ∑' t : Lattice, Real.exp (-a * stepNorm t)) := by
  have hcut := cut_data ha hs haW h
  have href := reference_data ha haW h
  obtain ⟨-, hgbL, -, -, hg, hgb, -, hshift, -, hcmp, -⟩ := h
  have hleg := hg.1
  have hL : 1 ≤ g.L := by have := hleg.2.1; omega
  have : NeZero g.L := ⟨by omega⟩
  have hrow : ∀ x, HasSum (gb.liftP φ Cb x) 1 := hgb.2.2.2.2.2.2.2.1
  let v := fun x => Stiff.alignedPrediction g gb φ Cb x Y
  let u := Stiff.blockStart g Y
  have hv : v = fun x => gb.liftP φ Cb ((Equiv.addRight (g.L • Y - u)) x) Y := by
    funext x
    change gb.liftP φ Cb (x - u + g.L • Y) Y = gb.liftP φ Cb (x + (g.L • Y - u)) Y
    congr 1
    abel
  have hvs : Summable v := by
    rw [hv]
    exact ((Equiv.addRight (g.L • Y - u)).summable_iff
      (f := fun x => gb.liftP φ Cb x Y)).mpr (href.summable_column Y)
  have hvt : ∑' x, v x = (g.L : ℝ) ^ 2 := by
    rw [hv, (Equiv.addRight (g.L • Y - u)).tsum_eq (fun x => gb.liftP φ Cb x Y)]
    exact reference_column_sum (gb.liftP φ Cb) hshift hrow Y (href.summable_column Y)
  let E := Bp * Real.exp (-α * cutDistance ((Periods.square g.coarse g.coarse).proj Y) / g.L)
  have hE : 0 ≤ E := mul_nonneg hBp.le (Real.exp_pos _).le
  have hb (x : Lattice) : ‖g.liftP φ C x Y - v x‖ ≤
      E * Real.exp (-a * stepNorm (g.liftIndex x - Y)) := by
    refine (hcmp x Y).trans ?_
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← neg_mul a]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (Real.exp_pos _).le
    exact div_le_self hBp.le (by exact_mod_cast hL)
  have hes := (GradIrregularWeights.summable_exp_liftIndex g hleg ha Y).mul_left E
  have h' := tsum_of_norm_bounded hes.hasSum hb
  rw [(hcut.summable_column Y).tsum_sub hvs, hvt, tsum_mul_left, Real.norm_eq_abs] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (tsum_liftIndex_le g hleg ha Y) hE)

end GradStripMass

open GradStripMass GradStripFold in
theorem GradStripMass.proof : GradStripMass.Stmt := by
  intro a B A D α rate aW BW Bp ha hB _ _ hα _ haW _ hBp
  refine ⟨1, one_pos, fun s hs _ => ⟨2, le_rfl, fun L hL => ?_⟩⟩
  let S := ∑' t : Lattice, Real.exp (-s * stepNorm t)
  let T := ∑' t : Lattice, Real.exp (-(a / 2) * stepNorm t)
  let T' := ∑' t : Lattice, Real.exp (-a * stepNorm t)
  let N : ℝ := ((4 * L + 5 : ℕ) : ℝ) ^ 2
  let E := B * S * (2 + 2 / a)
  let F := Bp * max 1 ((L : ℝ) / α)
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hT : 0 ≤ T := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hT' : 0 ≤ T' := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hN : 0 ≤ N := sq_nonneg _
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hB.le hS) (by positivity)
  have hF : 0 ≤ F := mul_nonneg hBp.le (le_trans zero_le_one (le_max_left _ _))
  refine ⟨E * (N * T) + F * (N * T') + 1, by positivity, ?_⟩
  intro g gb φ K Kb C Cb W Wb hgL h Y
  have hcut := cut_data ha hs haW h
  have hmass := rowMass_push ha haW hs h Y
  have hnear := row_mass_near ha haW hs h
  have hcol := column_sum_near ha haW hs hBp h Y
  obtain ⟨-, -, -, -, hg, -⟩ := h
  obtain ⟨hleg, -, -, -, -, -, hpred, -⟩ := hg
  subst hgL
  let ψ := gradCutWeight g.coarse Y
  have hψ : 0 ≤ ψ := cutWeight_nonneg _ _
  let p := fun x => g.liftP φ C x Y
  let r := fun x => rowMass (planeFold g.fine W) ((Periods.square g.fine g.fine).proj x)
  have hp : Summable p := hcut.summable_column Y
  have hterm (x : Lattice) : ‖p x * (r x - 1)‖ ≤
      E * ψ * Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Y)) := by
    let n : ℝ := stepNorm (g.liftIndex x - Y)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have h1 : |p x| ≤ B * Real.exp (-a * n) := prediction_decay hpred x Y
    have h2 : |r x - 1| ≤ S * ((2 + n) * ψ) :=
      (hnear x).trans (mul_le_mul_of_nonneg_left (cutWeight_parent g hleg x Y) hS)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hB.le (Real.exp_pos _).le)).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (linear_exp_le ha hn)
      (mul_nonneg (mul_nonneg hB.le hS) hψ)
    change _ ≤ B * S * (2 + 2 / a) * ψ * Real.exp (-(a / 2) * n)
    linear_combination h3
  have hes := (GradIrregularWeights.summable_exp_liftIndex g hleg (half_pos ha) Y).mul_left
    (E * ψ)
  have hfirst : |∑' x, p x * (r x - 1)| ≤ E * (N * T) * ψ := by
    have h' := tsum_of_norm_bounded hes.hasSum hterm
    rw [tsum_mul_left, Real.norm_eq_abs] at h'
    refine h'.trans ((mul_le_mul_of_nonneg_left
      (tsum_liftIndex_le g hleg (half_pos ha) Y) (mul_nonneg hE hψ)).trans_eq ?_)
    change E * ψ * (N * T) = E * (N * T) * ψ
    ring
  have hsecond : |(∑' x, p x) - (g.L : ℝ) ^ 2| ≤ F * (N * T') * ψ := by
    refine hcol.trans ?_
    have h1 := exp_cut_le hα (show 0 < g.L by omega)
      (cutDistance ((Periods.square g.coarse g.coarse).proj Y))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hBp.le)
      (mul_nonneg hN hT')
    refine h2.trans_eq ?_
    change Bp * (max 1 ((g.L : ℝ) / α) * ψ) * (N * T') = F * (N * T') * ψ
    ring
  have hprs : Summable (fun x => p x * (r x - 1)) := Summable.of_norm_bounded hes hterm
  have hsplit : (∑' x, p x * r x) = (∑' x, p x * (r x - 1)) + ∑' x, p x := by
    rw [← hprs.tsum_add hp]
    exact tsum_congr fun x => by ring
  have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
  have hL0 : (g.L : ℝ) ≠ 0 := by positivity
  have heq : (g.L : ℝ)⁻¹ ^ 2 * (∑' x, p x * r x) - 1 =
      (g.L : ℝ)⁻¹ ^ 2 * ((∑' x, p x * (r x - 1)) + ((∑' x, p x) - (g.L : ℝ) ^ 2)) := by
    rw [hsplit]
    field_simp
    ring
  have hinv : |(g.L : ℝ)⁻¹ ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL1)
  rw [hmass]
  change |(g.L : ℝ)⁻¹ ^ 2 * (∑' x, p x * r x) - 1| ≤ _
  rw [heq, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hinv).trans ((abs_add_le _ _).trans ?_)
  refine (add_le_add hfirst hsecond).trans ?_
  change E * (N * T) * ψ + F * (N * T') * ψ ≤ (E * (N * T) + F * (N * T') + 1) * ψ
  linarith

end SigmaModel

end
