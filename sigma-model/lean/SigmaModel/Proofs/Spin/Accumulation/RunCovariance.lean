module

public import SigmaModel.Proofs.Spin.Accumulation.Lower
public import SigmaModel.Proofs.Spin.Accumulation.UpperSum
public import SigmaModel.Proofs.Spin.Accumulation.Noise
public import SigmaModel.Proofs.Spin.Accumulation.RunTelescope
public import SigmaModel.Proofs.Spin.Accumulation.Period

/-! Combining the two covariance ranges in `SpinVarianceAccumulation`, L3761–L3783. -/

public section

namespace SigmaModel.SpinAccumulation

open ObsTrace SpinPredictionBounds Real
open scoped NNReal

noncomputable section

/-- The covariance error with the level index simplified. -/
@[expose] def levelError {n : ℕ} (T : TraceTower) (X : TorusChain) (b : ℕ → ℝ)
    (β : ℝ) (D : SpinPredictionData n 1 T.grid b 0) (i : ℕ) :
    Lattice → Lattice → ℝ :=
  spinCovError X T.grid b β T.C (fun x q => spinRankOne (D.eval (X.per (0+i)) i x q))

private theorem error_pointwise {n : ℕ} (T : TraceTower) (X : TorusChain) (b : ℕ → ℝ)
    (β : ℝ) (D : SpinPredictionData n 1 T.grid b 0) (i : ℕ) {A M : ℝ}
    (h : SpinCovPointwise T.C β X i D M A) (x y : Lattice) :
    |levelError T X b β D i x y| ≤ A*(spinNoise (b i)^4/
      (1+(X.per i).dist ((X.per i).proj (T.anc 0 i x)) ((X.per i).proj (T.anc 0 i y)))^2+
      (b i)^(-M)) := by
  have hd (k : ℕ) (hk : k = i) :
      (X.per k).dist ((X.per k).proj (T.anc 0 i x)) ((X.per k).proj (T.anc 0 i y)) =
        (X.per i).dist ((X.per i).proj (T.anc 0 i x)) ((X.per i).proj (T.anc 0 i y)) := by
    subst k; rfl
  have hh := h x y
  change |levelError T X b β D i x y| ≤ _ at hh
  rw [hd (0+i) (Nat.zero_add _)] at hh
  exact hh

private theorem error_common {n : ℕ} (T : TraceTower) (X : TorusChain) (b : ℕ → ℝ)
    (β : ℝ) (D : SpinPredictionData n 1 T.grid b 0) (i : ℕ) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (h : SpinCovCommon T.C β X i D T.a A)
    (u : Lattice →₀ ℝ) (hz : u.sum (fun _ a => a) = 0)
    (hanc : ∀ x ∈ u.support, T.anc 0 i x = 0)
    (hrow : ∀ x ∈ u.support, ∀ y ∈ u.support,
      StarLe T.a 0 (fun z => T.row 0 i x z-T.row 0 i y z) R) :
    |spinQuadratic (levelError T X b β D i) u| ≤
      mass u^2*A*(spinNoise (b i)^4*R+spinNoise (b i)^5) := by
  simpa only [levelError,Nat.zero_add] using common_error_bound hA hR h u 0 hz hanc hrow

private theorem covariance_replacement {n : ℕ} (T : TraceTower) (X : TorusChain)
    (b : ℕ → ℝ) (β : ℝ) (D : SpinPredictionData n 1 T.grid b 0)
    (u : Lattice →₀ ℝ) (s B : ℝ) (i : ℕ) (hb : 0 < b i) :
    weightedCov D X β u s i - ((n:ℝ)-1)/B*spinQuadratic
      (spinPeriodCov (X.per 0) T.grid T.C i) u =
    spinQuadratic (fun x y =>
      ((n:ℝ)-1)*(D.amplitude i x/s*(D.amplitude i y/s)/b i-1/B)*
        spinPeriodCov (X.per 0) T.grid T.C i x y +
      (D.amplitude i x/s)*(D.amplitude i y/s)*levelError T X b β D i x y) u := by
  unfold weightedCov
  rw [← quadratic_scale,sub_eq_add_neg,← show spinQuadratic (fun x y =>
      -(((n:ℝ)-1)/B*spinPeriodCov (X.per 0) T.grid T.C i x y)) u =
      -spinQuadratic (fun x y => ((n:ℝ)-1)/B*spinPeriodCov (X.per 0) T.grid T.C i x y) u
      from by simp [spinQuadratic,Finsupp.sum,mul_neg,Finset.sum_neg_distrib]]
  rw [← quadratic_add]
  apply quadratic_congr u
  intro x _ y _
  simp only [levelError,spinCovError,Nat.zero_add,noise_sq hb]
  ring

/-- Below the terminal cell scale, the microscopic period induces precisely
the ancestor period used by the lower-range estimate. -/
theorem tower_side_div {L t m i : ℕ} (hL : 0 < L) (hi : i ≤ m) :
    L^m*t/L^i = towerSide L t m i := by
  rw [show L^m*t = L^i*towerSide L t m i by
    unfold towerSide
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]]
  exact Nat.mul_div_cancel_left _ (pow_pos hL _)

/-- One common budget for all constants used in the two sums. -/
structure CovBudget (K R V Ac As Krow A W : ℝ) : Prop where
  one : 1 ≤ K
  exp : V*R^2 ≤ K
  pt : 32*Ac ≤ K
  cm : 16*As*Krow ≤ K
  tail : 32*As ≤ K
  row : R ≤ K
  cov : V ≤ K
  diff : Krow ≤ K
  weight : 2*A ≤ K
  coef : 2*W ≤ K

private theorem covBudget_exists (R V Ac As Krow A W : ℝ)
    (hR : 0 < R) (hV : 0 < V) (hAc : 0 < Ac) (hAs : 0 < As)
    (hKr : 0 < Krow) (hA : 0 < A) (hW : 0 < W) :
    ∃ K, CovBudget K R V Ac As Krow A W := by
  let K := 1+V*R^2+32*Ac+16*As*Krow+32*As+R+V+Krow+2*A+2*W
  have h1 : 0 ≤ V*R^2 := by positivity
  have h2 : 0 ≤ 16*As*Krow := by positivity
  refine ⟨K,?_⟩
  constructor <;> dsimp [K] <;> linarith

private theorem lower_condition {n : ℕ} (T : TraceTower) [NeZero T.L] {t m j : ℕ} [NeZero t]
    {b B : ℕ → ℝ} {β M₀ M Ac As Krow A W K : ℝ}
    (hn : 3 ≤ n) (hAc : 0 < Ac) (hM : 2 ≤ M)
    (hK : CovBudget K T.B T.M Ac As Krow A W)
    (s : PrefixScales n T.L j m b B β M₀)
    (D : SpinPredictionData n 1 T.grid b 0)
    (i : ℕ) (hi : i < j)
    (hc : SpinCovPointwise T.C β (rectChain (towerSide T.L t m) (towerSide T.L t m)) i D M Ac)
    (x y : Lattice) :
    let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
    let P := Periods.square (T.L^m*t/T.L^i) (T.L^m*t/T.L^i)
    let r := P.dist (P.proj (T.anc 0 i x)) (P.proj (T.anc 0 i y))
    |spinPeriodCov (X.per 0) T.grid T.C i x y| ≤ K*exp (-T.a*r) ∧
    |levelError T X b β D i x y| ≤ K/(B j^2*(1+r)^2)+K*(b i)^(-M) := by
  intro X P r
  have hL : 2 ≤ T.L := by have := T.large; omega
  have him : i < m := hi.trans_le s.depth
  have h := period_covariance_decay T t m i him x y
  have hside := tower_side_div (t := t) T.side_pos him.le
  have hr : r = (X.per i).dist ((X.per i).proj (T.anc 0 i x))
      ((X.per i).proj (T.anc 0 i y)) := by
    exact congrArg (fun k => (Periods.square k k).dist
      ((Periods.square k k).proj (T.anc 0 i x))
      ((Periods.square k k).proj (T.anc 0 i y))) hside
  rw [hr]
  have hpt := error_pointwise T X b β D i hc x y
  have hB₁ := s.mean.terminal.trans (s.mean.B_large hn hL s.depth)
  have hg := noise_budget hB₁ (s.mean.noise i him.le).le (s.bi hn hL him.le) hM
  have hKa : Ac ≤ K := by linarith [hK.pt]
  have hKb : 16*Ac ≤ K := by linarith [hK.pt]
  refine ⟨h.trans (mul_le_mul_of_nonneg_right hK.exp (exp_nonneg _)),?_⟩
  refine hpt.trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hKa
    (rpow_nonneg (s.mean.b_pos him.le).le _))
  have h := mul_le_mul_of_nonneg_left hg.2.1 hAc.le
  rw [← mul_div_assoc] at h
  calc
    _ = (Ac*spinNoise (b i)^4)/(1+(X.per i).dist
      ((X.per i).proj (T.anc 0 i x)) ((X.per i).proj (T.anc 0 i y)))^2 := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right (h.trans
      (div_le_div_of_nonneg_right (show Ac*16 ≤ K by linarith) (sq_nonneg (B j))))
        (sq_nonneg _)).trans_eq (div_div _ _ _)

private theorem row_common_centre (T : TraceTower) {j i : ℕ} {ρ Krow : ℝ}
    (hi : j ≤ i) (x y : Lattice)
    (hx : x ∈ spinDescendants (T.L^j) 0 none) (hy : y ∈ spinDescendants (T.L^j) 0 none)
    (hrows : ∀ i ≥ j, ∀ x y, T.anc 0 j x = T.anc 0 j y →
      StarLe T.a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) (Krow*ρ^(i-j))) :
    StarLe T.a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) (Krow*ρ^(i-j)) :=
  hrows i hi x y ((ancestor_cell T.φ T.side_pos j hx j le_rfl).trans
    (ancestor_cell T.φ T.side_pos j hy j le_rfl).symm)

private theorem upper_common_error {n : ℕ} (T : TraceTower) (X : TorusChain)
    {j i : ℕ} {b B : ℕ → ℝ} {β Ac As Krow A W K ρ : ℝ}
    (D : SpinPredictionData n 1 T.grid b 0)
    (hK : CovBudget K T.B T.M Ac As Krow A W)
    (hAs : 0 ≤ As) (hKr : 0 ≤ Krow) (hρ : 0 ≤ ρ) (hji : j ≤ i)
    (hg4 : spinNoise (b i)^4 ≤ 16/(B j)^2)
    (hg5 : spinNoise (b i)^5 ≤ 32/(B j)^2*(sqrt (B j))⁻¹)
    (hc : SpinCovCommon T.C β X i D T.a As)
    (u : Lattice →₀ ℝ) (hz : u.sum (fun _ a => a) = 0)
    (hu : u.support ⊆ spinDescendants (T.L^j) 0 none)
    (hrows : ∀ i ≥ j, ∀ x y, T.anc 0 j x = T.anc 0 j y →
      StarLe T.a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) (Krow*ρ^(i-j))) :
    |spinQuadratic (levelError T X b β D i) u| ≤
      K*mass u^2/(B j)^2*(ρ^(i-j)+(sqrt (B j))⁻¹) := by
  have hanc (x : Lattice) (hx : x ∈ u.support) : T.anc 0 i x = 0 :=
    ancestor_cell T.φ T.side_pos j (hu hx) i hji
  have H := error_common T X b β D i hAs (by positivity) hc u hz hanc
    (fun x hx y hy => hanc x hx ▸ row_common_centre T hji x y (hu hx) (hu hy) hrows)
  refine H.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hg4 (show 0 ≤ Krow*ρ^(i-j) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add h₁ hg5)
    (show 0 ≤ mass u^2*As by positivity)
  refine h₂.trans ?_
  have hh := add_le_add (mul_le_mul_of_nonneg_right hK.cm (pow_nonneg hρ (i-j)))
    (mul_le_mul_of_nonneg_right hK.tail (inv_nonneg.mpr (sqrt_nonneg (B j))))
  convert mul_le_mul_of_nonneg_right hh (show 0 ≤ mass u^2/B j^2 by positivity) using 1 <;> ring

private theorem upper_condition {n : ℕ} (T : TraceTower) {t m j : ℕ} [NeZero T.L] [NeZero t]
    {b B : ℕ → ℝ} {β M₀ M Ac As Krow A W K ρ : ℝ}
    (hn : 3 ≤ n) (hAc : 0 < Ac) (hAs : 0 < As) (hM : 2 ≤ M)
    (hKr : 0 < Krow) (hρ : 0 < ρ) (hA : 0 < A) (hW : 0 < W)
    (hK : CovBudget K T.B T.M Ac As Krow A W)
    (s : PrefixScales n T.L j m b B β M₀) (D : SpinPredictionData n 1 T.grid b 0)
    (hw : WeightBudget n j m b B (fun i x => D.amplitude i x/spinAmplitude n 1 β (B j)) A W)
    (u : Lattice →₀ ℝ) (hz : u.sum (fun _ a => a) = 0)
    (hu : u.support ⊆ spinDescendants (T.L^j) 0 none)
    (i : ℕ) (hji : j ≤ i) (him : i < m)
    (hrows : ∀ i ≥ j, ∀ x y, T.anc 0 j x = T.anc 0 j y →
      StarLe T.a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) (Krow*ρ^(i-j)))
    (hc : let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
          SpinCovPointwise T.C β X i D M Ac ∧ SpinCovCommon T.C β X i D T.a As) :
    let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
    let p := periodRow T X
    let Q := periodKernel T X
    let w := fun i x => D.amplitude i x/spinAmplitude n 1 β (B j)
    let v := baseline n B j
    let E := levelError T X b β D
    B j/4 ≤ b i ∧ 0 ≤ v i ∧ v i ≤ 1 ∧
      (∀ x ∈ u.support, |w i x| ≤ 2 ∧ |w i x-v i| ≤ K/B j) ∧
      |v i^2/b i-1/B j| ≤ K*(1+(i-j : ℕ))/B j^2 ∧
      (∀ x y, |Q i x y| ≤ K) ∧
      (∀ x ∈ u.support, ∑ z, |p i x z| ≤ K) ∧
      (∀ x ∈ u.support, ∑ z, |p i x z-p i 0 z| ≤ K*ρ^(i-j)) ∧
      (∀ x ∈ u.support, ∀ y ∈ u.support, |E i x y| ≤ K/B j^2) ∧
      |spinQuadratic (E i) u| ≤ K*mass u^2/B j^2*(ρ^(i-j)+(sqrt (B j))⁻¹) := by
  intro X p Q w v E
  have hL : 2 ≤ T.L := by have := T.large; omega
  have hB := s.base_pos hn hL
  have hB₁ := s.mean.terminal.trans (s.mean.B_large hn hL s.depth)
  have hp := baseline_pos s hn hL him.le
  have ht := baseline_high s hn hL him.le hji
  have hg := noise_budget hB₁ (s.mean.noise i him.le).le (s.bi hn hL him.le) hM
  have hpow : baseline n B j i^2 ≤ 1 := by nlinarith
  refine ⟨s.bi hn hL him.le,hp.le,ht,?_ ,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨(hw.value i him.le x).trans (by linarith),
      (hw.difference i him.le x).trans (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*A by positivity)).trans
          (by simpa using hK.weight)) hB.le)⟩
  · refine (hw.base i him.le).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    rw [Nat.sub_eq_zero_of_le hji,Nat.cast_zero,add_zero]
    have h₁ := mul_le_mul_of_nonneg_left hpow hW.le
    have h₂ := mul_le_mul_of_nonneg_right hK.coef (show 0 ≤ (1+(i-j : ℕ):ℝ) by positivity)
    nlinarith only [h₁,h₂,mul_nonneg hW.le (Nat.cast_nonneg (α := ℝ) (i-j))]
  · intro v z
    exact (period_kernel_bound T X i v z).trans hK.cov
  · intro x hx
    exact (period_row_mass T X i x).trans hK.row
  · intro x hx
    exact (period_row_difference T X i x 0 T.rate_pos.le
      (row_common_centre T hji x 0 (hu hx) (zero_mem_cell _ (pow_pos T.side_pos _)) hrows)).trans
        (mul_le_mul_of_nonneg_right hK.diff (by positivity))
  · intro x hx y hy
    have H := error_pointwise T X b β D i hc.1 x y
    have hx' : T.anc 0 i x = 0 := ancestor_cell T.φ T.side_pos j (hu hx) i hji
    have hy' : T.anc 0 i y = 0 := ancestor_cell T.φ T.side_pos j (hu hy) i hji
    rw [hx',hy'] at H
    have hzero : (X.per i).dist ((X.per i).proj 0) ((X.per i).proj 0) = 0 :=
      le_antisymm ((ObsEnergy.dist_le (X.per i) (z := 0) (by simp)).trans
        (by simp [euclNorm])) (Tools.dist_nonneg _ _ _)
    simp only [hzero,add_zero,one_pow,div_one] at H
    refine H.trans ?_
    have hh := add_le_add hg.2.1 hg.2.2.2
    refine (mul_le_mul_of_nonneg_left hh hAc.le).trans ?_
    rw [show Ac*(16/B j^2+16/B j^2) = 32*Ac/B j^2 by ring]
    exact div_le_div_of_nonneg_right hK.pt (sq_nonneg _)
  · exact upper_common_error T X D hK hAs.le hKr.le hρ.le hji hg.2.1 hg.2.2.1
      hc.2 u hz hu hrows

/-- The sum of the two error ranges with constants fixed independently of the
tower, period, stiffness and array. -/
theorem covariance_sum (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (φ : ℝ → ℝ)
    (a R V Ac As ρ Krow h A W M : ℝ)
    (ha : 0 < a) (hR : 0 < R) (hV : 0 < V) (hAc : 0 < Ac) (hAs : 0 < As)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hKr : 0 < Krow) (hh : 0 < h)
    (hA : 0 < A) (hW : 0 < W) (hM : 2*spinNu n 1+6 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : TraceTower) (_hL' : T.L = L) (_hφ : T.φ = φ)
      (_ha' : T.a = a) (_hR' : T.B = R) (_hV' : T.M = V) [NeZero T.L]
      {j m t : ℕ} [NeZero t] {b B : ℕ → ℝ} {β M₀ : ℝ}
      (_s : PrefixScales n T.L j m b B β M₀)
      (_hm : m = j+⌈h*log (B j)⌉₊)
      (D : SpinPredictionData n 1 T.grid b 0)
      (_hcov : let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
       ∀ i < m, SpinCovPointwise T.C β X i D M Ac ∧ SpinCovCommon T.C β X i D T.a As),
      (∀ i ≥ j, ∀ x y, T.anc 0 j x = T.anc 0 j y →
        StarLe T.a (T.anc 0 i x) (fun z => T.row 0 i x z-T.row 0 i y z) (Krow*ρ^(i-j))) →
      WeightBudget n j m b B (fun i x => D.amplitude i x/spinAmplitude n 1 β (B j)) A W →
      ∀ (u : Lattice →₀ ℝ), u.sum (fun _ a => a) = 0 →
      u.support ⊆ spinDescendants (T.L^j) 0 none →
      let X := rectChain (towerSide T.L t m) (towerSide T.L t m)
      |∑ i ∈ Finset.range m, weightedCov D X β u (spinAmplitude n 1 β (B j)) i -
        ((n:ℝ)-1)/B j*∑ i ∈ Finset.range m, spinQuadratic (spinPeriodCov
          (X.per 0) T.grid T.C i) u| ≤ C*spinArraySizeSq T.L j u/(B j)^2 := by
  obtain ⟨K,hK⟩ := covBudget_exists R V Ac As Krow A W hR hV hAc hAs hKr hA hW
  obtain ⟨Cl,hCl,Hl⟩ := lower_sum hn hL φ a K W M ha hK.one hW hM
  obtain ⟨Cu,hCu,Hu⟩ := upper_sum hn ρ K h hρ hρ₁ hK.one hh
  refine ⟨Cl+Cu,by positivity,?_⟩
  intro T hL' hφ ha' hR' hV' _ j m t _ b B β M₀ s hm D hcov hrows hw u hz hu X
  subst L φ a R V
  let S := spinAmplitude n 1 β (B j)
  let V := spinPeriodCov (X.per 0) T.grid T.C
  let E := levelError T X b β D
  let w := fun i x => D.amplitude i x/S
  let err i := spinQuadratic (fun x y => ((n:ℝ)-1)*(w i x*w i y/b i-1/B j)*V i x y +
    w i x*w i y*E i x y) u
  have hB := s.base_pos hn hL
  have hB₁ := s.mean.terminal.trans (s.mean.B_large hn hL s.depth)
  have hν := spinNu_nonneg (l := 1) hn
  have hM₂ : 2 ≤ M := by linarith
  have hlow := Hl (j := j) (m := m) (R := T.L^m*t)
    ((pow_dvd_pow T.L s.depth).trans (dvd_mul_right _ _)) b B β M₀ A s u hu w hw V E
    (fun i hi x hx y hy => lower_condition T hn hAc hM₂ hK s D i hi
      (hcov i (hi.trans_le s.depth)).1 x y)
  have hu' := Hu hB₁ hm u hz X (periodRow T X) (periodKernel T X) w b (baseline n B j) E
    (fun i hi => upper_condition T hn hAc hAs hM₂ hKr hρ hA hW hK s D hw u hz hu i
      (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 hrows (hcov i (Finset.mem_Ico.mp hi).2))
  have hupper : |∑ i ∈ Finset.Ico j m, err i| ≤ Cu*spinArraySizeSq T.L j u/(B j)^2 := by
    refine (le_of_eq ?_).trans (hu'.trans ?_)
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have him := (Finset.mem_Ico.mp hi).2
      apply quadratic_congr u
      intro x _ y _
      dsimp [err,V]
      rw [period_covariance_eq T t m i him]
    · gcongr
      exact mass_sq _ _ u hu
  have hsum : |∑ i ∈ Finset.range m, err i| ≤ (Cl+Cu)*spinArraySizeSq T.L j u/(B j)^2 := by
    rw [← Finset.sum_range_add_sum_Ico _ s.depth]
    exact (abs_add_le _ _).trans ((add_le_add hlow hupper).trans_eq (by ring))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  have he (i : ℕ) (hi : i ∈ Finset.range m) :
      weightedCov D X β u S i-((n:ℝ)-1)/B j*spinQuadratic (V i) u = err i :=
    covariance_replacement T X b β D u S (B j) i (s.mean.b_pos (Finset.mem_range.mp hi).le)
  exact (show _ = |∑ i ∈ Finset.range m, err i| from congrArg abs
    (Finset.sum_congr rfl he)) ▸ hsum

end

end SigmaModel.SpinAccumulation



