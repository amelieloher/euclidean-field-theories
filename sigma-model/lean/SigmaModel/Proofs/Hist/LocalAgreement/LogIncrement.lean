module

public import SigmaModel.Proofs.Hist.LocalAgreement.Absence
public import SigmaModel.Proofs.Hist.LocalAgreement.FiniteTelescoping
public import SigmaModel.Proofs.Hist.Log.Tools
public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# HistoryLogIncrement, P2:L2182–2187 and L2808–2817

Telescoping successive singleton exclusions reduces the log partition increment
to changes in absence probabilities. Their spatial decay is summable from the
set on which the state changes.
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryLogIncrement

open Hist Compact HistoryLocalAgreement
noncomputable section

private theorem log_lipschitz {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have one_way {u w : ℝ} (hu : 1 / 2 ≤ u) (hw : 1 / 2 ≤ w) :
      Real.log u - Real.log w ≤ 2 * |u - w| := by
    have hu₀ : 0 < u := by linarith
    have hw₀ : 0 < w := by linarith
    rw [← Real.log_div hu₀.ne' hw₀.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu₀ hw₀)).trans ?_
    rw [div_sub_one hw₀.ne', div_le_iff₀ hw₀]
    have hm := mul_le_mul_of_nonneg_right hw (abs_nonneg (u - w))
    linarith [le_abs_self (u - w)]
  exact abs_le.mpr ⟨by linarith [one_way hy hx, abs_sub_comm y x], one_way hx hy⟩

private theorem setDistance_sum {R : ℕ} [NeZero R] {A : Finset (Site R R)}
    (hA : A.Nonempty) {v K : ℝ}
    (hsum : ∀ a : Site R R, ∑ x, Real.exp (-v * siteDist a x) ≤ K) :
    ∑ x : Site R R, Real.exp (-v * setDistance {x} A) ≤ A.card * K := by
  have hnear (x : Site R R) : ∃ a ∈ A, setDistance {x} A = siteDist x a := by
    unfold setDistance
    have hne : (({x} : Finset (Site R R)) ×ˢ A).Nonempty :=
      (Finset.singleton_nonempty x).product hA
    rw [dite_eq_left hne]
    obtain ⟨⟨y, a⟩, hp, he⟩ := Finset.exists_mem_eq_inf' hne (fun xy => siteDist xy.1 xy.2)
    obtain ⟨hy, ha⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_singleton.mp hy] at he
    exact ⟨a, ha, he⟩
  calc
    _ ≤ ∑ x : Site R R, ∑ a ∈ A, Real.exp (-v * siteDist a x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨a, ha, he⟩ := hnear x
      rw [he, SquareTorus.siteDist_comm x a]
      exact Finset.single_le_sum (f := fun a => Real.exp (-v * siteDist a x))
        (fun _ _ => Real.exp_nonneg _) ha
    _ = ∑ a ∈ A, ∑ x : Site R R, Real.exp (-v * siteDist a x) := Finset.sum_comm
    _ ≤ _ := by simpa using (Finset.sum_le_sum (s := A) fun a _ => hsum a)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem agree_radius {r r' : State X Y n} {A : Finset (Site R R)}
    (h : d.Agree (Finset.univ \ A) r r') (x : Site R R)
    (hx : 0 < setDistance {x} A) :
    d.Agree (Compact.neighbourhood {x} (setDistance {x} A - 1)) r r' := by
  intro z hz
  apply h z
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzA => ?_⟩
  obtain ⟨y, hy, hyd⟩ := (Finset.mem_filter.mp hz).2
  rw [Finset.mem_singleton.mp hy, SquareTorus.siteDist_comm] at hyd
  have hle := HistLog.setDistance_le (Finset.mem_singleton_self x) hzA
  omega

omit [DecidableEq X] [DecidableEq Y] in
private theorem mean_absence_bounds (E : Set d.Word) (r : State X Y n)
    [IsProbabilityMeasure (d.π E r)] (x : Site R R)
    {q : ℝ} (hq : d.moment E r x 1 ≤ q) :
    1 - q ≤ ∫ γ, absence d {x} γ ∂d.π E r ∧ (∫ γ, absence d {x} γ ∂d.π E r) ≤ 1 := by
  rw [mean_absence]
  have hm := (meeting_measure_le d E r {x}).trans (by simpa using hq)
  exact ⟨by linarith, sub_le_self _ measureReal_nonneg⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem log_absence_change {r r' : State X Y n} {A : Finset (Site R R)}
    (h : d.Agree (Finset.univ \ A) r r') {v B c : ℝ} (hv : 0 < v) (hB : 0 < B)
    (E : Set d.Word) [IsProbabilityMeasure (d.π E r)] [IsProbabilityMeasure (d.π E r')]
    (x : Site R R) (hsmall : B * Real.exp (-c * d.b) ≤ 1 / 2)
    (hm : d.moment E r x 1 ≤ B * Real.exp (-c * d.b))
    (hm' : d.moment E r' x 1 ≤ B * Real.exp (-c * d.b))
    (hagree : ∀ l : ℕ, d.Agree (Compact.neighbourhood {x} l) r r' →
      ‖(∫ γ, (absence d {x} γ : ℂ) ∂d.π E r) -
        ∫ γ, (absence d {x} γ : ℂ) ∂d.π E r'‖ ≤ B * Real.exp (-c * d.b - v * l)) :
    |Real.log (∫ γ, absence d {x} γ ∂d.π E r) -
      Real.log (∫ γ, absence d {x} γ ∂d.π E r')| ≤
      (2 * B * Real.exp v * Real.exp (-c * d.b)) * Real.exp (-v * setDistance {x} A) := by
  let p := ∫ γ, absence d {x} γ ∂d.π E r
  let p' := ∫ γ, absence d {x} γ ∂d.π E r'
  obtain ⟨h₁, h₂⟩ := mean_absence_bounds E r x hm
  obtain ⟨h₁', h₂'⟩ := mean_absence_bounds E r' x hm'
  refine (log_lipschitz (x := p) (y := p') (by linarith) (by linarith)).trans ?_
  by_cases hx : 0 < setDistance {x} A
  · have hh := hagree _ (agree_radius h x hx)
    simp only [integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hh
    have he : (-c * d.b - v * ((setDistance {x} A - 1 : ℕ) : ℝ)) =
        v + (-c * d.b) + (-v * setDistance {x} A) := by
      rw [Nat.cast_sub (by omega : 1 ≤ setDistance {x} A), Nat.cast_one]
      ring
    rw [he, Real.exp_add, Real.exp_add] at hh
    calc
      _ ≤ 2 * (B * ((Real.exp v * Real.exp (-c * d.b)) *
          Real.exp (-v * setDistance {x} A))) :=
        mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  · have hzero : setDistance {x} A = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    have hab : |p - p'| ≤ B * Real.exp (-c * d.b) := abs_le.mpr ⟨by linarith, by linarith⟩
    refine (mul_le_mul_of_nonneg_left hab (by norm_num)).trans ?_
    have hv₁ : 1 ≤ Real.exp v := Real.one_le_exp hv.le
    nlinarith [mul_le_mul_of_nonneg_left hv₁
      (show 0 ≤ B * Real.exp (-c * d.b) by positivity)]

omit [DecidableEq X] [DecidableEq Y] in
private theorem telescope_partition {r r' : State X Y n} {E : Set d.Word}
    (hfull : d.Z (E ∪ meetingWords d Finset.univ) r =
      d.Z (E ∪ meetingWords d Finset.univ) r')
    (hmeet : meetingWords d ∅ = ∅)
    (hZ : ∀ S : Finset (Site R R), 0 < d.Z (E ∪ meetingWords d S) r)
    (hZ' : ∀ S : Finset (Site R R), 0 < d.Z (E ∪ meetingWords d S) r')
    (hdiv : ∀ (S : Finset (Site R R)) (x : Site R R),
      (∫ γ, absence d {x} γ ∂d.π (E ∪ meetingWords d S) r) =
        d.Z (E ∪ meetingWords d (insert x S)) r / d.Z (E ∪ meetingWords d S) r)
    (hdiv' : ∀ (S : Finset (Site R R)) (x : Site R R),
      (∫ γ, absence d {x} γ ∂d.π (E ∪ meetingWords d S) r') =
        d.Z (E ∪ meetingWords d (insert x S)) r' / d.Z (E ∪ meetingWords d S) r')
    {W : Site R R → ℝ}
    (hlocal : ∀ (S : Finset (Site R R)) (x : Site R R),
      |Real.log (∫ γ, absence d {x} γ ∂d.π (E ∪ meetingWords d S) r) -
        Real.log (∫ γ, absence d {x} γ ∂d.π (E ∪ meetingWords d S) r')| ≤ W x) :
    |Real.log (d.Z E r') - Real.log (d.Z E r)| ≤ ∑ x, W x := by
  let f (S : Finset (Site R R)) :=
    Real.log (d.Z (E ∪ meetingWords d S) r') - Real.log (d.Z (E ∪ meetingWords d S) r)
  have hstep (S : Finset (Site R R)) (x : Site R R) : |f S - f (insert x S)| ≤ W x := by
    have hh := hlocal S x
    rw [hdiv S x, hdiv' S x, Real.log_div (hZ _).ne' (hZ _).ne',
      Real.log_div (hZ' _).ne' (hZ' _).ne'] at hh
    convert hh using 2
    dsimp [f]
    ring
  have hdist (S : Finset (Site R R)) (x : Site R R) :
      dist (f S) (f (insert x S)) ≤ W x := by
    simpa only [Real.dist_eq] using hstep S x
  simpa only [Real.dist_eq, f, Finset.empty_union, hfull, sub_self, sub_zero, hmeet,
    Set.union_empty] using dist_finset_union_le_sum f W hdist Finset.univ ∅

/-- Log partition increments on a single grid. -/
theorem _root_.SigmaModel.HistoryLogIncrement.proof_of (hAgree : HistoryLocalAgreement.Stmt)
    (hMom : HistoryMoments.Stmt) :
    HistoryLogIncrement.Stmt := by
  intro α hα
  obtain ⟨v, hv, hAgree⟩ := hAgree α hα
  obtain ⟨K, hK, hsum⟩ := CompactLocalCentres.exp_siteDist_sum hv
  refine ⟨v, hv, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Ba, ca, ba, hBa, hca, hba, hAgree⟩ :=
    hAgree n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Bm, cm, bm, hBm, hcm, hbm, hMom⟩ :=
    hMom n hn α hα C P c₀ cPath sStar hC hc₀ hcPath 1 le_rfl
  let c := min ca cm
  have hc : 0 < c := lt_min hca hcm
  let B := max Ba Bm
  have hB : 0 < B := hBa.trans_le (le_max_left _ _)
  refine ⟨2 * B * Real.exp v * K, c, max ba (max bm ((2 * B + 1) / c)),
    by positivity, hc, hba.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E hE r hr r' hr' A hag
  by_cases hA : A.Nonempty
  · have hdB : (2 * B + 1) / c ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
    have hsmall : B * Real.exp (-c * d.b) ≤ 1 / 2 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hcb : 2 * B + 1 ≤ d.b * c := (div_le_iff₀ hc).mp hdB
      linarith [Real.add_one_le_exp (c * d.b)]
    have hdb : 0 ≤ d.b := le_trans zero_le_one hd.positive.2.1
    have hmono (u : ℝ) (hu : c ≤ u) (l : ℕ) :
        Real.exp (-u * d.b - v * l) ≤ Real.exp (-c * d.b - v * l) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hu hdb])
    let D (S : Finset (Site R R)) := E ∪ meetingWords d S
    have hD (S) : MeasurableSet (D S) := hE.union (measurableSet_meetingWords d S)
    have hnorm (S) := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath
      R hR X Y J d hd hs (D S) (hD S)
    have hZ (S) (u) (hu : u ∈ d.chart) : 0 < d.Z (D S) u :=
      zero_lt_one.trans_le (((hnorm S).2.2.2.2.2 u hu).2.1)
    have hdiv (S) (x : Site R R) (u) (hu : u ∈ d.chart) :
        (∫ γ, absence d {x} γ ∂d.π (D S) u) = d.Z (D (insert x S)) u / d.Z (D S) u := by
      have hm : Measurable (d.weight (D S) u) :=
        (hnorm S).2.2.1.comp (measurable_const.prodMk measurable_id)
      have he : D S ∪ meetingWords d {x} = D (insert x S) := by
        dsimp [D]
        rw [meetingWords_insert, Set.union_assoc]
      rw [absence_eq_div d (D S) u _ hm ((hnorm S).2.2.2.2.1 u hu) (hZ S u hu), he]
    let W (x : Site R R) := (2 * B * Real.exp v * Real.exp (-c * d.b)) *
      Real.exp (-v * setDistance {x} A)
    have hlocal (S) (x : Site R R) :
        |Real.log (∫ γ, absence d {x} γ ∂d.π (D S) r) -
          Real.log (∫ γ, absence d {x} γ ∂d.π (D S) r')| ≤ W x := by
      let := ((hnorm S).2.2.2.2.2 r hr).2.2.1
      let := ((hnorm S).2.2.2.2.2 r' hr').2.2.1
      have hmoment (u) (hu : u ∈ d.chart) : d.moment (D S) u x 1 ≤ B * Real.exp (-c * d.b) := by
        refine (hMom R hR X Y J d ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
          hd hs hi (D S) (hD S) u hu x).trans ?_
        have he := hmono cm (min_le_right _ _) 0
        simp only [Nat.cast_zero, mul_zero, sub_zero] at he
        exact mul_le_mul (le_max_right _ _) he (Real.exp_nonneg _) hB.le
      refine log_absence_change hag hv hB (D S) x hsmall (hmoment r hr) (hmoment r' hr') ?_
      intro l hl
      have hh := hAgree R hR X Y J d ((le_max_left _ _).trans hb) hd hs hi
        (D S) (D S) (hD S) (hD S) r hr r' hr' {x} l (Finset.singleton_nonempty _) hl
        (fun _ _ => Iff.rfl) _ (localTest_absence d {x})
        (fun γ => by simpa using absence_bound d {x} γ)
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hh
      exact hh.trans (mul_le_mul (le_max_left _ _) (hmono ca (min_le_left _ _) l)
        (Real.exp_nonneg _) hB.le)
    have hmeet : meetingWords d ∅ = ∅ := by ext g; simp [meetingWords]
    have ht := telescope_partition (partition_full_eq d E r r' hr hr' hd) hmeet
      (fun S => hZ S r hr) (fun S => hZ S r' hr')
      (fun S x => hdiv S x r hr) (fun S x => hdiv S x r' hr') hlocal
    refine ht.trans ?_
    simp only [W, ← Finset.mul_sum]
    calc
      _ ≤ (2 * B * Real.exp v * Real.exp (-c * d.b)) * (A.card * K) :=
        mul_le_mul_of_nonneg_left (setDistance_sum hA (hsum R)) (by positivity)
      _ = _ := by ring
  · have hA' := Finset.not_nonempty_iff_eq_empty.mp hA
    have heq : r = r' := by
      apply Prod.ext <;> funext x
      · exact hag (Sum.inl x) (by simp [hA'])
      · exact hag (Sum.inr x) (by simp [hA'])
    simp [heq, hA']

end
end SigmaModel.HistoryLogIncrement
