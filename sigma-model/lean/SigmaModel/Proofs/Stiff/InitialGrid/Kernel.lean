module

public import SigmaModel.Proofs.Stiff.InitialGrid.Energy
public import SigmaModel.Proofs.Stiff.InitialGrid.Match
public import SigmaModel.Statements.Stiff.Reference
import SigmaModel.Proofs.Pred.ShortestLift.Geometry
import SigmaModel.Proofs.Pred.ShortestLift.Moment
import SigmaModel.Proofs.Pred.ShortestLift.Bounds

/-!
# The plane lift of a short-range matrix and its comparison on a smaller torus

For CompactInitialGrid (P2:L2993). The correction to the Laplacian on the reference torus is lifted
to the plane by shortest representatives; folded to a torus of a quarter of the side it agrees with
a matched matrix up to terms which decay in the distance and in the distance to the cuts.
-/

public section

open SigmaModel.Compact SigmaModel.Pred SigmaModel.Stiff
open scoped ENNReal Matrix

namespace SigmaModel.CompactInitialGrid

variable {R R' : ℕ} [NeZero R] [NeZero R']

/-- The graph-length exponential sum on the plane. -/
@[expose] noncomputable def stepSum (a : ℝ) : ℝ := ∑' z : Lattice, Real.exp (-a * stepNorm z)

theorem stepSum_nonneg (a : ℝ) : 0 ≤ stepSum a := tsum_nonneg fun _ => Real.exp_nonneg _

/-- The plane correction: the shortest lift of the row at the origin. -/
@[expose] noncomputable def row (D : Matrix (Site R R) (Site R R) ℝ) (w : Lattice) : ℝ :=
  shortestLift R D 0 w

theorem laplaceForm_support : (Function.support laplaceForm).Finite := by
  refine ((Set.finite_range nb).insert 0).subset fun w hw => ?_
  by_cases h0 : w = 0
  · exact Or.inl h0
  by_cases h1 : stepNorm w = 1
  · obtain ⟨i, hi⟩ := (stepNorm_eq_one_iff w).mp h1
    exact Or.inr ⟨i, hi.symm⟩
  · exact absurd (by rw [laplaceForm, ite_eq_right h0, ite_eq_right h1]) hw

theorem row_support (hR : 3 ≤ R) (D : Matrix (Site R R) (Site R R) ℝ) :
    (Function.support (row D)).Finite :=
  (CutShortestLift.proof R hR D).2.1 0

theorem laplaceForm_hasSum : HasSum laplaceForm 0 := by
  have h := ((hasSum_ite_eq (0 : Lattice) (1 : ℝ)).mul_left 4).sub
    (hasSum_sum (s := Finset.univ) fun i _ => hasSum_ite_eq (nb i) (1 : ℝ))
  have h0 : (4 : ℝ) * 1 - ∑ _i : Fin 4, (1 : ℝ) = 0 := by norm_num
  rw [h0] at h
  exact h.congr_fun laplaceForm_eq

private theorem fibre_summable (S : ℕ) [NeZero S] (κ : Lattice → ℝ)
    (hκ : (Function.support κ).Finite) (x y : Site S S) :
    Summable (fun z : {z : Lattice // (Periods.square S S).proj z = y} =>
      κ ((z : Lattice) - (Periods.square S S).lift x)) := by
  refine summable_of_hasFiniteSupport ?_
  refine hκ.preimage (f := fun z : {z : Lattice // (Periods.square S S).proj z = y} =>
    (z : Lattice) - (Periods.square S S).lift x) ?_
  exact fun a _ b _ h => Subtype.ext (sub_left_injective h)

theorem planeFold_add (S : ℕ) [NeZero S] (κ κ' : Lattice → ℝ)
    (hκ : (Function.support κ).Finite) (hκ' : (Function.support κ').Finite) :
    planeFold S (convKer (κ + κ')) = planeFold S (convKer κ) + planeFold S (convKer κ') := by
  ext x y
  exact (fibre_summable S κ hκ x y).tsum_add (fibre_summable S κ' hκ' x y)

omit [NeZero R] [NeZero R'] in
private theorem shortest_translation {S : ℕ} [NeZero S] (hS : 3 ≤ S)
    (D : Matrix (Site S S) (Site S S) ℝ) (ht : ∀ x y z, D (x + z) (y + z) = D x y) :
    convKer (row D) = shortestLift S D := by
  funext x y
  exact ((CutShortestLift.proof S hS D).2.2.2.2.2.2.1 ht x y).symm

/-- The plane lift of the reference matrix folds back to it. -/
theorem planeFold_row (hR : 3 ≤ R) (D : Matrix (Site R R) (Site R R) ℝ)
    (ht : ∀ x y z, D (x + z) (y + z) = D x y) :
    planeFold R (convKer (laplaceForm + row D)) = lap R + D := by
  rw [planeFold_add R _ _ laplaceForm_support (row_support hR D),
    shortest_translation hR D ht, (CutShortestLift.proof R hR D).2.2.1]
  rfl

omit [NeZero R] in
theorem referenceLift_eq (D : Matrix (Site R R) (Site R R) ℝ) :
    referenceLift R laplaceForm (lap R + D) = laplaceForm + row D := by
  funext w
  have : lap R + D - planeFold R (convKer laplaceForm) = D := add_sub_cancel_left _ _
  unfold referenceLift
  rw [this]
  rfl

theorem row_hasSum (hR : 3 ≤ R) (D : Matrix (Site R R) (Site R R) ℝ)
    (hrow : ∀ x, ∑ y, D x y = 0) : HasSum (row D) 0 :=
  (CutShortestLift.proof R hR D).2.2.2.2.2.1 hrow 0

theorem row_symmetries (hR : 3 ≤ R) (D : Matrix (Site R R) (Site R R) ℝ)
    (hr : ∀ x y, D (-x.1, x.2) (-y.1, y.2) = D x y)
    (hs : ∀ x y, D (x.2, x.1) (y.2, y.1) = D x y) (w : Lattice) :
    row D (quarterTurn w) = row D w ∧ row D (swapAxes w) = row D w := by
  have hswap (w : Lattice) : row D (swapAxes w) = row D w := by
    have h := (CutShortestLift.proof R hR D).2.2.2.2.2.2.2.2 hs 0 w
    have h0 : swapAxes 0 = 0 := by ext j; fin_cases j <;> simp [swapAxes]
    rwa [h0] at h
  have href (w : Lattice) : row D (fun j => if j = 0 then -w j else w j) = row D w := by
    have h := (CutShortestLift.proof R hR D).2.2.2.2.2.2.2.1 hr 0 w
    have h0 : (fun j : Fin 2 => if j = 0 then -(0 : Lattice) j else (0 : Lattice) j) = 0 := by
      ext j
      simp
    rwa [h0] at h
  refine ⟨?_, hswap w⟩
  have : quarterTurn w = fun j => if j = 0 then -swapAxes w j else swapAxes w j := by
    ext j
    fin_cases j <;> simp [quarterTurn, swapAxes]
  rw [this, href, hswap]

theorem laplaceForm_symmetries (w : Lattice) :
    laplaceForm (quarterTurn w) = laplaceForm w ∧ laplaceForm (swapAxes w) = laplaceForm w := by
  have key (z : Lattice) (hn : stepNorm z = stepNorm w) (h0 : z = 0 ↔ w = 0) :
      laplaceForm z = laplaceForm w := by
    unfold laplaceForm
    simp only [hn, h0]
  have hz (z : Lattice) : z = 0 ↔ z 0 = 0 ∧ z 1 = 0 :=
    ⟨fun h => by simp [h], fun h => by ext j; fin_cases j <;> simp [h.1, h.2]⟩
  constructor
  · refine key _ (by simp [stepNorm, quarterTurn, add_comm]) ?_
    rw [hz, hz w]
    simp [quarterTurn, and_comm]
  · refine key _ (by simp [stepNorm, swapAxes, add_comm]) ?_
    rw [hz, hz w]
    simp [swapAxes, and_comm]

omit [NeZero R] in
theorem row_bound {C v : ℝ} (hC : 0 ≤ C) (D : Matrix (Site R R) (Site R R) ℝ)
    (hD : ∀ x y, |D x y| ≤ C * Real.exp (-v * siteDist x y)) (w : Lattice) :
    |row D w| ≤ C * Real.exp (-v * stepNorm w) := by
  have h := Pred.ShortestLift.entry_bound C v hC D hD 0 w
  have e : stepNorm (0 - w) = stepNorm w := by simp [stepNorm]
  rwa [e] at h

/-- The strip norm of the correction, uniformly in the side. -/
theorem row_strip {C v h : ℝ} (hC : 0 ≤ C) (hv : h < v) (D : Matrix (Site R R) (Site R R) ℝ)
    (hR : 3 ≤ R) (hD : ∀ x y, |D x y| ≤ C * Real.exp (-v * siteDist x y)) :
    driftStripNorm (row D) h ≤ ENNReal.ofReal (C * stepSum (v - h)) := by
  have hs : Summable (fun z => |row D z| * Real.exp (h * stepNorm z)) := by
    refine summable_of_hasFiniteSupport ((row_support hR D).subset fun z hz => ?_)
    intro h0
    exact hz (by simp [h0])
  refine Pred.ShortestLift.stripNorm_le_weighted_sum hs ?_
  have hg := (Pred.ShortestLift.summable_stepNorm_exp (sub_pos.mpr hv)).mul_left C
  refine (hs.tsum_le_tsum (fun z => ?_) hg).trans_eq (by rw [tsum_mul_left, stepSum])
  refine (mul_le_mul_of_nonneg_right (row_bound hC D hD z) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A representative other than the centred one is long. -/
private theorem other_representative {S : ℕ} [NeZero S] (t : Site S S) (w : Lattice)
    (hw : (Periods.square S S).proj w = t) (hne : w ≠ (Periods.square S S).lift t) :
    stepNorm ((Periods.square S S).lift t) ≤ stepNorm w ∧ S ≤ 2 * stepNorm w := by
  have coord (u : ZMod S) (k : ℤ) (hk : (k : ZMod S) = u) :
      u.valMinAbs.natAbs ≤ k.natAbs ∧ (k ≠ u.valMinAbs → S ≤ 2 * k.natAbs) := by
    have hu : ((u.valMinAbs : ℤ) : ZMod S) = u := ZMod.coe_valMinAbs u
    have hle := ZMod.natAbs_valMinAbs_le u
    refine ⟨ZMod.natAbs_min_of_le_div_two S _ _ (hu.trans hk.symm) hle, fun hk' => ?_⟩
    have hdvd : (S : ℤ) ∣ k - u.valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hk, hu, sub_self]
    have := Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hk')
    rw [Int.natAbs_natCast] at this
    omega
  have h0 := coord t.1 (w 0) (by rw [← hw]; rfl)
  have h1 := coord t.2 (w 1) (by rw [← hw]; rfl)
  have l0 : (Periods.square S S).lift t 0 = t.1.valMinAbs := rfl
  have l1 : (Periods.square S S).lift t 1 = t.2.valMinAbs := rfl
  constructor
  · unfold stepNorm
    rw [l0, l1]
    exact Nat.add_le_add h0.1 h1.1
  · have : w 0 ≠ t.1.valMinAbs ∨ w 1 ≠ t.2.valMinAbs := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      refine hne (funext fun j => ?_)
      fin_cases j
      · exact hc.1
      · exact hc.2
    unfold stepNorm
    rcases this with h | h
    · have := h0.2 h
      omega
    · have := h1.2 h
      omega

/-- The correction at a displacement which is centred on the smaller torus. -/
private theorem row_centred (hR : 3 ≤ R) (hRR : 4 * R ≤ R')
    (D : Matrix (Site R' R') (Site R' R') ℝ) (t : Site R R) :
    row D ((Periods.square R R).lift t) =
      D 0 ((Periods.square R' R').proj ((Periods.square R R).lift t)) := by
  set w := (Periods.square R R).lift t with hw
  have h0 : (w 0).natAbs ≤ R / 2 := ZMod.natAbs_valMinAbs_le t.1
  have h1 : (w 1).natAbs ≤ R / 2 := ZMod.natAbs_valMinAbs_le t.2
  have hcen (k : ℤ) (hk : k.natAbs ≤ R / 2) : (k : ZMod R').valMinAbs = k := by
    rw [ZMod.valMinAbs_spec]
    exact ⟨rfl, by omega, by omega⟩
  have hl : (Periods.square R' R').lift ((Periods.square R' R').proj w) = w := by
    funext j
    fin_cases j
    · exact hcen _ h0
    · exact hcen _ h1
  have hd : siteDist 0 ((Periods.square R' R').proj w) = stepNorm w := by
    conv_rhs => rw [← hl]
    rw [Bg.PathGeometry.dist_comm]
    unfold siteDist stepNorm
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    rfl
  have hn : stepNorm w ≤ R := by
    unfold stepNorm
    omega
  have hc : shortestCount R' ((Periods.square R' R').proj w) = 1 := by
    unfold shortestCount
    rw [Finset.card_eq_one]
    refine ⟨(w 0, w 1), ?_⟩
    have hw' : ![w 0, w 1] = w := by
      funext j
      fin_cases j <;> rfl
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hp, hs⟩
      have he : ![a.1, a.2] = w := by
        by_contra hne
        have := (other_representative _ _ hp (by rwa [hl])).2
        omega
      exact Prod.ext (congrFun he 0) (congrFun he 1)
    · rintro rfl
      refine ⟨?_, by rw [hw'], by rw [hw', hd]⟩
      have m0 : w 0 ∈ Finset.Icc (-(R' : ℤ)) R' := Finset.mem_Icc.mpr (by omega)
      have m1 : w 1 ∈ Finset.Icc (-(R' : ℤ)) R' := Finset.mem_Icc.mpr (by omega)
      exact Finset.mem_product.mpr ⟨m0, m1⟩
  unfold row shortestLift
  dsimp only
  rw [sub_zero, ite_eq_left hd.symm, hc, Nat.cast_one, div_one, map_zero]

omit [NeZero R] [NeZero R'] in
/-- The centred representative of a displacement has the graph length. -/
private theorem stepNorm_centred (x y : Site R R) :
    stepNorm ((Periods.square R R).lift (y - x)) = siteDist x y := by
  rw [Bg.PathGeometry.dist_comm]
  rfl

omit [NeZero R'] in
/-- Both coordinates are at least the cut distance away from the cuts. -/
private theorem cut_coords (x : Site R R) :
    cutDistance x ≤ x.1.val ∧ x.1.val + cutDistance x ≤ R ∧ cutDistance x ≤ x.2.val ∧
      x.2.val + cutDistance x ≤ R ∧ 2 * cutDistance x ≤ R := by
  have e1 : siteDist x (0, x.2) = min x.1.val (R - x.1.val) := by
    unfold siteDist
    rw [← ZMod.valMinAbs_natAbs_eq_min]
    simp
  have e2 : siteDist x (x.1, 0) = min x.2.val (R - x.2.val) := by
    unfold siteDist
    rw [← ZMod.valMinAbs_natAbs_eq_min]
    simp
  have hcd : cutDistance x = min (min x.1.val (R - x.1.val)) (min x.2.val (R - x.2.val)) := by
    rw [cutDistance, e1, e2]
  have := x.1.val_lt
  have := x.2.val_lt
  omega

omit [NeZero R'] in
/-- The wrapped images of the plane correction are small in the distance and in the distance to
the cuts. -/
private theorem fold_tail {v C : ℝ} (hv : 0 < v) (hC : 0 ≤ C)
    (D : Matrix (Site R' R') (Site R' R') ℝ)
    (hD : ∀ x y, |D x y| ≤ C * Real.exp (-v * siteDist x y)) (x y : Site R R)
    [DecidableEq {z : Lattice // (Periods.square R R).proj z = y}]
    (z₀ : {z : Lattice // (Periods.square R R).proj z = y})
    (h₀ : (z₀ : Lattice) =
      (Periods.square R R).lift x + (Periods.square R R).lift (y - x)) :
    |∑' z : {z : Lattice // (Periods.square R R).proj z = y},
        if z = z₀ then 0 else row D ((z : Lattice) - (Periods.square R R).lift x)| ≤
      C * stepSum (v / 2) * Real.exp (-(v / 16) * (siteDist x y + cutDistance x)) := by
  let P := Periods.square R R
  let w := P.lift (y - x)
  let T := {z : Lattice // P.proj z = y}
  let f : T → ℝ := fun z => row D ((z : Lattice) - P.lift x)
  have hrw : stepNorm w = siteDist x y := stepNorm_centred x y
  have hca := cut_coords x
  set r := siteDist x y
  set c := cutDistance x
  let E := Real.exp (-(v / 16) * (r + c))
  have hE : 0 < E := Real.exp_pos _
  change |∑' z : T, if z = z₀ then 0 else f z| ≤ C * stepSum (v / 2) * E
  have hinj : Function.Injective (fun z : T => (z : Lattice) - P.lift x) :=
    fun a b h => Subtype.ext (sub_left_injective h)
  have hs := Pred.ShortestLift.summable_stepNorm_exp (half_pos hv)
  let g : T → ℝ := fun z => C * E * Real.exp (-(v / 2) * stepNorm ((z : Lattice) - P.lift x))
  have hg : Summable g := (hs.comp_injective hinj).mul_left (C * E)
  have hle (z : T) : ‖if z = z₀ then 0 else f z‖ ≤ g z := by
    split_ifs with h
    · rw [norm_zero]
      positivity
    have hp : P.proj ((z : Lattice) - P.lift x) = y - x := by
      rw [map_sub, z.property, P.proj_lift]
    have hne : (z : Lattice) - P.lift x ≠ w := by
      intro e
      refine h (Subtype.ext ?_)
      change (z : Lattice) = z₀.val
      rw [h₀]
      change (z : Lattice) = P.lift x + w
      rw [← e, add_sub_cancel]
    obtain ⟨l1, l2⟩ := other_representative (y - x) _ hp hne
    change stepNorm w ≤ _ at l1
    rw [hrw] at l1
    refine (row_bound hC D hD _).trans ?_
    change C * _ ≤ C * E * _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.exp_add, Real.exp_le_exp]
    have a : (r : ℝ) ≤ stepNorm ((z : Lattice) - P.lift x) := by exact_mod_cast l1
    have b : (c : ℝ) ≤ stepNorm ((z : Lattice) - P.lift x) := by
      have : c ≤ stepNorm ((z : Lattice) - P.lift x) := by omega
      exact_mod_cast this
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have hn : Summable (fun z => ‖if z = z₀ then 0 else f z‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have h2 := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hle hg)
  refine h2.trans ?_
  change ∑' z, C * E * _ ≤ _
  rw [tsum_mul_left, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) hE.le
  exact (hs.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ => Real.exp_nonneg _)
    (fun _ => le_rfl) hs

/-- The centred image is compared with the matched matrix, by decay far from each other and by
the matching otherwise. -/
private theorem centred_compare {v : ℝ} (hv : 0 < v) (hR : 3 ≤ R) (hRR : 4 * R ≤ R')
    (Da : Matrix (Site R R) (Site R R) ℝ) (D : Matrix (Site R' R') (Site R' R') ℝ)
    (ht : ∀ x y z, D (x + z) (y + z) = D x y) {C Cm : ℝ} (hC : 0 ≤ C) (hCm : 0 ≤ Cm)
    (hDa : ∀ x y, |Da x y| ≤ C * Real.exp (-v * siteDist x y))
    (hD : ∀ x y, |D x y| ≤ C * Real.exp (-v * siteDist x y))
    (hm : ∀ (s : ℕ) (x y : Site R R), Margin s x → Margin s y →
      |Da x y - D (moveSite R' x) (moveSite R' y)| ≤ Cm * Real.exp (-v * s / 3))
    (x y : Site R R) :
    |Da x y - row D ((Periods.square R R).lift (y - x))| ≤
      Real.exp v * (Cm + 2 * C) *
        Real.exp (-(v / 16) * (siteDist x y + cutDistance x)) := by
  let P := Periods.square R R
  let w := P.lift (y - x)
  have hrw : stepNorm w = siteDist x y := stepNorm_centred x y
  have h0 : (w 0).natAbs ≤ R / 2 := ZMod.natAbs_valMinAbs_le (y - x).1
  have h1 : (w 1).natAbs ≤ R / 2 := ZMod.natAbs_valMinAbs_le (y - x).2
  have hca := cut_coords x
  have hrow : row D w = D 0 ((Periods.square R' R').proj w) := row_centred hR hRR D (y - x)
  have hfar : |Da x y - row D w| ≤ 2 * C * Real.exp (-v * siteDist x y) := by
    have a := hDa x y
    have b := row_bound hC D hD w
    rw [hrw] at b
    exact (abs_sub _ _).trans ((add_le_add a b).trans_eq (by ring))
  change |Da x y - row D w| ≤ _
  set r := siteDist x y
  set c := cutDistance x
  have hwr : (w 0).natAbs + (w 1).natAbs = r := hrw
  let E := Real.exp (-(v / 16) * (r + c))
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have finish {K : ℝ} (hK : 0 ≤ K) (hKle : K ≤ Cm + 2 * C) {e : ℝ}
      (he : e ≤ v + -(v / 16) * (r + c)) (h : |Da x y - row D w| ≤ K * Real.exp e) :
      |Da x y - row D w| ≤ Real.exp v * (Cm + 2 * C) * E := by
    refine h.trans ((mul_le_mul hKle (Real.exp_le_exp.mpr he) (Real.exp_nonneg _)
      (by positivity)).trans_eq ?_)
    rw [Real.exp_add]
    simp only [E]
    ring
  by_cases hcase : 2 * r ≤ c ∧ 4 ≤ c
  swap
  · have hcr : (c : ℝ) ≤ 2 * r + 3 := by
      have : c ≤ 2 * r + 3 := by omega
      exact_mod_cast this
    refine finish (K := 2 * C) (by positivity) (by linarith) ?_ hfar
    nlinarith
  obtain ⟨hcr, hc4⟩ := hcase
  let s := c / 2 - 2
  have hxr : Margin r x := by
    unfold Margin
    omega
  have hmove := (moveSite_add (R' := R') hxr w hwr.le).1
  have hy : x + P.proj w = y := by
    rw [P.proj_lift]
    abel
  change moveSite R' (x + P.proj w) = _ at hmove
  rw [hy] at hmove
  have v1 := cast_add_of_range x.1 (w 0) (a := x.1.val) (s := r) hxr.1 hxr.2.1 (by omega) rfl
  have v2 := cast_add_of_range x.2 (w 1) (a := x.2.val) (s := r)
    hxr.2.2.1 hxr.2.2.2 (by omega) rfl
  have y1 : x.1 + (w 0 : ZMod R) = y.1 := congrArg Prod.fst hy
  have y2 : x.2 + (w 1 : ZMod R) = y.2 := congrArg Prod.snd hy
  rw [y1] at v1
  rw [y2] at v2
  have mx : Margin s x := by
    unfold Margin
    omega
  have my : Margin s y := by
    unfold Margin
    omega
  have hmatch := hm s x y mx my
  have htr : D (moveSite R' x) (moveSite R' y) = D 0 ((Periods.square R' R').proj w) := by
    have := ht 0 ((Periods.square R' R').proj w) (moveSite R' x)
    rwa [zero_add, add_comm _ (moveSite R' x), ← hmove] at this
  rw [htr, ← hrow] at hmatch
  have hsc : (c : ℝ) ≤ 2 * s + 5 := by
    have : c ≤ 2 * s + 5 := by omega
    exact_mod_cast this
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  rcases le_total ((s : ℝ) / 3) r with h | h
  · refine finish (K := 2 * C) (by positivity) (by linarith) ?_ hfar
    nlinarith
  · refine finish (K := Cm) hCm (by linarith) ?_ hmatch
    nlinarith

/-- Comparison of a matched matrix on the torus with the fold of the plane correction. -/
theorem fold_compare {v : ℝ} (hv : 0 < v) (hR : 3 ≤ R) (hRR : 4 * R ≤ R')
    (Da : Matrix (Site R R) (Site R R) ℝ) (D : Matrix (Site R' R') (Site R' R') ℝ)
    (ht : ∀ x y z, D (x + z) (y + z) = D x y) {C Cm : ℝ} (hC : 0 ≤ C) (hCm : 0 ≤ Cm)
    (hDa : ∀ x y, |Da x y| ≤ C * Real.exp (-v * siteDist x y))
    (hD : ∀ x y, |D x y| ≤ C * Real.exp (-v * siteDist x y))
    (hm : ∀ (s : ℕ) (x y : Site R R), Margin s x → Margin s y →
      |Da x y - D (moveSite R' x) (moveSite R' y)| ≤ Cm * Real.exp (-v * s / 3))
    (x y : Site R R) :
    |Da x y - planeFold R (convKer (row D)) x y| ≤
      (Real.exp v * (Cm + 2 * C) + C * stepSum (v / 2)) *
        Real.exp (-(v / 16) * (siteDist x y + cutDistance x)) := by
  have hR' : 3 ≤ R' := by omega
  let P := Periods.square R R
  let w := P.lift (y - x)
  let T := {z : Lattice // P.proj z = y}
  let f : T → ℝ := fun z => row D ((z : Lattice) - P.lift x)
  have hz : P.proj (P.lift x + w) = y := by
    rw [map_add, P.proj_lift, P.proj_lift]
    abel
  let z₀ : T := ⟨_, hz⟩
  have hf : Summable f := fibre_summable R (row D) (row_support hR' D) x y
  have hfold : planeFold R (convKer (row D)) x y = ∑' z, f z := rfl
  have hz0 : f z₀ = row D w := congrArg (row D) (add_sub_cancel_left _ _)
  classical
  have hsplit := hf.tsum_eq_add_tsum_ite z₀
  have htail := fold_tail hv hC D hD x y z₀ rfl
  have hmain := centred_compare hv hR hRR Da D ht hC hCm hDa hD hm x y
  rw [hfold, hsplit, hz0, sub_add_eq_sub_sub]
  refine (abs_sub _ _).trans ((add_le_add hmain htail).trans_eq ?_)
  ring

end SigmaModel.CompactInitialGrid
