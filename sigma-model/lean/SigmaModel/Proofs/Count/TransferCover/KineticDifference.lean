module

public import SigmaModel.Defs.Step.Restore

/-! Comparing the kinetic terms in the mask transfer (L7023–L7027). -/

public section

namespace SigmaModel

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

/-- The squared root coefficient in one kinetic term is multiplied by an inner
product of two chord vectors, with a uniform bound on all configurations. -/
theorem Restoration.rootPart_sub_le (R S : Restoration 𝕜 n)
    (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) :
    |R.rootPart Y e f h V - S.rootPart Y e f h V| ≤
      2 * coarseEndWeight Periods.plane e Y *
        |R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
            R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2 -
          S.geom.edge S.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
            S.geom.edge S.lvl (toPlane (h.1 - e.1)) e.2 h.2| := by
  classical
  let A := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
    R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2
  let B := S.geom.edge S.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
    S.geom.edge S.lvl (toPlane (h.1 - e.1)) e.2 h.2
  let w := coarseEndWeight Periods.plane e Y
  have hw : 0 ≤ w := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have hd (g : EdgeOf Lattice) : ‖Periods.plane.diff V g‖ ≤ 2 := by
    unfold Periods.diff
    simpa [one_add_one_eq_two] using
      norm_sub_le (V (Periods.plane.tip g) : Amb n) (V g.1 : Amb n)
  have hi : |inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h)| ≤ 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [mul_le_mul (hd f) (hd h) (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))]
  change |w / 2 * A * inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h) -
    w / 2 * B * inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h)| ≤ 2 * w * |A - B|
  rw [show w / 2 * A * inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h) -
    w / 2 * B * inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h) =
      w / 2 * (A - B) * inner ℝ (Periods.plane.diff V f) (Periods.plane.diff V h) by
    ring]
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hw (by norm_num))]
  calc
    _ ≤ w / 2 * |A - B| * 4 :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (div_nonneg hw (by norm_num))
        (abs_nonneg (A - B)))
    _ = _ := by ring

private theorem abs_average_sub_le {ι : Type} (A : Finset ι) (f g : ι → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ A, |f x - g x| ≤ B) :
    |(∑ x ∈ A, f x) / A.card - (∑ x ∈ A, g x) / A.card| ≤ B := by
  by_cases hA : 0 < A.card
  · have hc : 0 < (A.card : ℝ) := by exact_mod_cast hA
    rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ A, B := Finset.sum_le_sum h
      _ = _ := by simp [mul_comm]
  · have hn : A.card = 0 := by omega
    simp [hn, hB]

/-- The root part of the kinetic mask change at a fixed triple of edges is
Lipschitz in the quadratic coefficient. All mask decisions are shared. -/
theorem Restoration.maskedRootAvg_sub_le (R S : Restoration 𝕜 n)
    (hs : R.sym = S.sym) (hu : R.u = S.u) (hR : R.geom.rStar = S.geom.rStar)
    (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) :
    |(∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) e -
      Periods.plane.short R.u (R.squareGraph Y f h) V) *
        R.rootPart Y e f h (Restoration.turned γ Y V)) / R.sym.card -
      (∑ γ ∈ S.sym, (Periods.plane.mask S.geom.rStar S.u (Restoration.turned γ Y V) e -
      Periods.plane.short S.u (S.squareGraph Y f h) V) *
        S.rootPart Y e f h (Restoration.turned γ Y V)) / S.sym.card| ≤
      2 * coarseEndWeight Periods.plane e Y *
        |R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
            R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2 -
          S.geom.edge S.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
            S.geom.edge S.lvl (toPlane (h.1 - e.1)) e.2 h.2| := by
  classical
  have hg : R.squareGraph Y f h = S.squareGraph Y f h := by
    simp only [Restoration.squareGraph, Restoration.graph, hs]
  rw [← hs, ← hu, ← hR, ← hg]
  apply abs_average_sub_le
  · have hw : 0 ≤ coarseEndWeight Periods.plane e Y := by
      unfold coarseEndWeight
      split_ifs <;> norm_num
    positivity
  · intro γ _
    rw [← mul_sub, abs_mul]
    have hm : |Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) e -
        (Periods.plane.short R.u (R.squareGraph Y f h) V : ℝ)| ≤ 1 := by
      unfold Periods.mask Periods.short
      split_ifs <;> norm_num
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      (R.rootPart_sub_le S Y e f h (Restoration.turned γ Y V))

/-- The summand of the nonlocal part of `energyChange` before grouping by support. -/
@[expose] noncomputable def Restoration.maskedRootContribution (R : Restoration 𝕜 n)
    (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (V : Config Lattice n) : ℝ :=
  (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ Y V) l.1 -
    Periods.plane.short R.u (R.squareGraph Y l.2.1 l.2.2) V) *
      R.rootPart Y l.1 l.2.1 l.2.2 (Restoration.turned γ Y V)) / R.sym.card

/-- Grouping the kinetic mask transfers by their common supports preserves
the bound on the sum of absolute differences of the contributing triples. -/
theorem Restoration.energyChange_sub_sum_le (R S : Restoration 𝕜 n)
    (hs : R.sym = S.sym) (hu : R.u = S.u) (hM : R.M = S.M)
    (hc : R.geom.c₀ = S.geom.c₀) (hd : R.geom.dStar = S.geom.dStar)
    (Y : Lattice) (V : Config Lattice n)
    (hF : Summable fun l => ‖R.maskedRootContribution Y l V‖)
    (hG : Summable fun l => ‖S.maskedRootContribution Y l V‖) :
    (Summable fun P => ‖R.energyChange Y P V - S.energyChange Y P V‖) ∧
      (∑' P, ‖R.energyChange Y P V - S.energyChange Y P V‖) ≤
        ∑' l, ‖R.maskedRootContribution Y l V - S.maskedRootContribution Y l V‖ := by
  classical
  let key := fun l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice =>
    Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2)
  let f := fun l => R.maskedRootContribution Y l V
  let g := fun l => S.maskedRootContribution Y l V
  have hg (f h : EdgeOf Lattice) : R.squareGraph Y f h = S.squareGraph Y f h := by
    simp only [Restoration.squareGraph, Restoration.graph, hs]
  have hstar : R.star Y = S.star Y := by
    simp only [Restoration.star, Restoration.graph, hs]
  have hEq (P : Finset Lattice) :
      ‖R.energyChange Y P V - S.energyChange Y P V‖ =
        ‖(∑' l : {l // key l = P}, f l) - (∑' l : {l // key l = P}, g l)‖ := by
    unfold Restoration.energyChange
    rw [← hM, ← hstar, ← hc, ← hd, ← hu]
    simp only [← hg, ← RCLike.ofReal_sub, RCLike.norm_ofReal, add_sub_add_left_eq_sub]
    let E : {l // key l = P} ≃ ↥({l | key l = P} : Set _) :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    have hts (a : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice → ℝ) :
        (∑' l : {l // key l = P}, a l) = ∑' l, if key l = P then a l else 0 := by
      calc
        _ = ∑' l : ↥({l | key l = P} : Set _), a l := E.tsum_eq _
        _ = ∑' l, Set.indicator {l | key l = P} a l := tsum_subtype _ _
        _ = _ := by
          apply tsum_congr
          intro l
          by_cases hl : key l = P <;> simp [Set.indicator, hl]
    have hft := hts f
    have hgt := hts g
    rw [hft, hgt]
    simp only [Real.norm_eq_abs, f, g, Restoration.maskedRootContribution, ← hu, ← hg, key]
  have hdiff : Summable fun l => ‖f l - g l‖ :=
    (hF.add hG).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hdom (P : Finset Lattice) :
      ‖R.energyChange Y P V - S.energyChange Y P V‖ ≤
        ∑' l : {l // key l = P}, ‖f l - g l‖ := by
    rw [hEq, ← (hF.subtype _).of_norm.tsum_sub (hG.subtype _).of_norm]
    exact norm_tsum_le_tsum_norm (hdiff.subtype _)
  have hs' := hdiff.hasSum.tsum_fiberwise key
  have hsum := hs'.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  exact ⟨hsum, (hsum.tsum_le_tsum hdom hs'.summable).trans_eq hs'.tsum_eq⟩

/-- The contribution itself has the same quadratic majorant, by comparison
with the zero edge kernel. -/
theorem Restoration.maskedRootContribution_abs_le (R : Restoration 𝕜 n)
    (Y : Lattice) (l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice)
    (V : Config Lattice n) :
    ‖R.maskedRootContribution Y l V‖ ≤
      2 * coarseEndWeight Periods.plane l.1 Y *
        |R.geom.edge R.lvl (toPlane (l.2.1.1 - l.1.1)) l.1.2 l.2.1.2 *
          R.geom.edge R.lvl (toPlane (l.2.2.1 - l.1.1)) l.1.2 l.2.2.2| := by
  let S : Restoration 𝕜 n := { R with geom := { R.geom with edge := fun _ _ _ _ => 0 } }
  have h := R.maskedRootAvg_sub_le S rfl rfl rfl Y l.1 l.2.1 l.2.2 V
  simpa [Restoration.maskedRootContribution, S, Restoration.rootPart, Real.norm_eq_abs,
    abs_div] using h

/-- At shared kinetic constant and symmetries, a raw energy term's
difference is bounded by the quadratic root difference times the chord
product. This estimate also applies on the affine curves. -/
theorem Restoration.squareAvg_sub_le_of_chords (R S : Restoration 𝕜 n)
    (hs : R.sym = S.sym) (hc : R.geom.c₀ = S.geom.c₀)
    (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ γ ∈ R.sym, ‖Periods.plane.diff (Restoration.turned γ Y V) f‖ ≤ a)
    (hh : ∀ γ ∈ R.sym, ‖Periods.plane.diff (Restoration.turned γ Y V) h‖ ≤ b) :
    |R.squareAvg Y e f h V - S.squareAvg Y e f h V| ≤
      coarseEndWeight Periods.plane e Y / 2 *
        |R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
            R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2 -
          S.geom.edge S.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
            S.geom.edge S.lvl (toPlane (h.1 - e.1)) e.2 h.2| * (a * b) := by
  classical
  let A := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
    R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2
  let B := S.geom.edge S.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
    S.geom.edge S.lvl (toPlane (h.1 - e.1)) e.2 h.2
  let w := coarseEndWeight Periods.plane e Y / 2
  have hw : 0 ≤ w := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  change |R.squareAvg Y e f h V - S.squareAvg Y e f h V| ≤ w * |A - B| * (a * b)
  unfold Restoration.squareAvg
  rw [← hs]
  apply abs_average_sub_le
  · positivity
  · intro γ hγ
    let W := Restoration.turned γ Y V
    have hi : |inner ℝ (Periods.plane.diff W f) (Periods.plane.diff W h)| ≤ a * b :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf γ hγ) (hh γ hγ) (norm_nonneg _) ha)
    unfold Restoration.squarePart
    rw [← hc, add_sub_add_left_eq_sub]
    change |w * A * inner ℝ (Periods.plane.diff W f) (Periods.plane.diff W h) -
      w * B * inner ℝ (Periods.plane.diff W f) (Periods.plane.diff W h)| ≤ _
    rw [show w * A * inner ℝ (Periods.plane.diff W f) (Periods.plane.diff W h) -
      w * B * inner ℝ (Periods.plane.diff W f) (Periods.plane.diff W h) =
        w * (A - B) * inner ℝ (Periods.plane.diff W f) (Periods.plane.diff W h) by ring]
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left hi (mul_nonneg hw (abs_nonneg _))

/-- The absolute ungrouped energy terms have the local diagonal bound
and a quadratic root bound. -/
theorem Restoration.squareAvg_abs_le (R : Restoration 𝕜 n)
    (Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) :
    |R.squareAvg Y e f h V| ≤ 2 * coarseEndWeight Periods.plane e Y *
      ((if f = e ∧ h = e then |R.geom.c₀| else 0) +
        |R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
          R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2|) := by
  classical
  let w := coarseEndWeight Periods.plane e Y
  let A := R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2 *
    R.geom.edge R.lvl (toPlane (h.1 - e.1)) e.2 h.2
  have hw : 0 ≤ w := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have hdiag : 0 ≤ (if f = e ∧ h = e then |R.geom.c₀| else 0) := by
    split_ifs <;> positivity
  have hB : 0 ≤ 2 * w * ((if f = e ∧ h = e then |R.geom.c₀| else 0) + |A|) :=
    mul_nonneg (by positivity) (add_nonneg hdiag (abs_nonneg _))
  have hterm (γ : Bool × Bool × Bool) (_ : γ ∈ R.sym) :
      |R.squarePart Y e f h (Restoration.turned γ Y V) - 0| ≤
        2 * w * ((if f = e ∧ h = e then |R.geom.c₀| else 0) + |A|) := by
    rw [sub_zero]
    let W := Restoration.turned γ Y V
    have hd (g : EdgeOf Lattice) : ‖Periods.plane.diff W g‖ ≤ 2 := by
      unfold Periods.diff
      simpa [one_add_one_eq_two] using
        norm_sub_le (W (Periods.plane.tip g) : Amb n) (W g.1 : Amb n)
    have hroot : |R.rootPart Y e f h W| ≤ 2 * w * |A| := by
      let S : Restoration 𝕜 n := { R with geom := {R.geom with edge := fun _ _ _ _ => 0} }
      simpa [S, Restoration.rootPart, w, A] using R.rootPart_sub_le S Y e f h W
    unfold Restoration.squarePart
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    apply add_le_add _ hroot
    split_ifs with hdiag'
    · rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hw, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (by positivity : 0 ≤ ‖Periods.plane.diff W e‖ ^ 2)]
      have hsq : ‖Periods.plane.diff W e‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Periods.plane.diff W e), hd e]
      calc
        _ ≤ w / 2 * |R.geom.c₀| * 4 := by
          apply mul_le_mul_of_nonneg_left hsq
          positivity
        _ = _ := by ring
    · simp
  have hh := abs_average_sub_le R.sym (fun γ => R.squarePart Y e f h (Restoration.turned γ Y V))
    (fun _ => 0) _ hB hterm
  simpa [Restoration.squareAvg, w, A] using hh

end SigmaModel
