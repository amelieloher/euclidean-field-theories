module

public import SigmaModel.Proofs.Lift.Lag.OneStep
public import SigmaModel.Proofs.Lift.Lag.Recurrence

/-! The lagged Duhamel estimate and recurrence for products (L4266–L4288). -/

public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace SigmaModel.LiftLag

open Bg.MixedNorm (squareNorm)

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
  {g : ℕ → StepGrid} {Cfree : ℕ → Lattice → Lattice → ℝ} {D : ℕ → LiftStepData n L}
  {μ : Measure (X.LocHistory J n)} [IsProbabilityMeasure μ]
  {b B : ℕ → ℝ} {k : ℕ} {p Ke R A c C₁ Bpred Rs Cpre : ℝ}
  {z : ∀ i, X.Grp i → X.LocHistory J n → ℝ}

abbrev PlaneSpace (n : ℕ) := EuclideanSpace ℝ (Bg.RotPlane n)

structure Argument (X : TorusChain) (g : ℕ → StepGrid)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (D : ℕ → LiftStepData n L)
    (μ : Measure (X.LocHistory J n)) (b B : ℕ → ℝ) (k : ℕ)
    (p Ke R A c C₁ Bpred Rs Cpre : ℝ) (z : ∀ i, X.Grp i → X.LocHistory J n → ℝ) : Prop where
  hp : 2 ≤ p
  edge_pos : 0 < Ke
  mass_pos : 0 < R
  chord_pos : 0 < A
  pred_pos : 0 < Bpred
  sum_pos : 0 < Rs
  pre_pos : 0 < Cpre
  step : StepControl X g Cfree D μ b k p Ke R A c C₁ z
  square : SquareBounds (E := PlaneSpace n) X g Cfree μ p k Bpred Rs
  square2 : SquareBounds (E := PlaneSpace n) X g Cfree μ (2*p) k Bpred Rs
  compatible : X.IsCompatible g k
  tower : ∃ (Ag : ℕ → ℝ) (F : FormClass) (κ : ℕ → Lattice → ℝ),
    (∀ j, (g j).IsRegular Ag) ∧ (∀ j, IsForm F (κ j)) ∧ IsFreeTower g κ Cfree
  log : ∀ i < k, 1 ≤ Real.log (b i)
  close : ∀ i < k, ∀ j, i ≤ j → j ≤ min k (i+2+locLag (2*C₁) (b i)) →
    b i / 2 ≤ b j ∧ b j ≤ 2*b i
  short : ∀ i < k, ((2+locLag (2*C₁) (b i) : ℕ) : ℝ) * Real.log (b i)^4 ≤ b i
  rare : ∀ i < k, ∀ j, i ≤ j → j ≤ k →
    Real.exp (-c*Real.log (b i)^5 + Cpre*(1+Real.log (B j))^3) ≤ 1

variable (a : LiftLabel (X.Grp k) n → ℝ)

@[expose] def gradSize (μ : Measure (X.LocHistory J n)) (p : ℝ)
    (D : ℕ → LiftStepData n L) (a : LiftLabel (X.Grp k) n → ℝ) (i : ℕ) : ℝ :=
  squareNorm μ p (liftSpatialGrad (X.per i).step (siteField (J := J) D a i))

@[expose] def initialSize (a : LiftLabel (X.Grp k) n → ℝ) : ℝ :=
  Real.sqrt (∑ e, ‖liftSpatialGrad (X.per k).step
    (fun x (_ : Unit) => liftAtSite a x) e ()‖^2)

theorem gradSize_terminal (hp : 0 < p) : gradSize μ p D a k = initialSize a := by
  unfold gradSize initialSize squareNorm liftSpatialGrad siteField
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [field_terminal]
  have he := lpNorm_const' (μ := μ) (p := ENNReal.ofReal p)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (liftAtSite a (e.1 + (X.per k).step e.2) - liftAtSite a e.1)
  rw [he]
  simp

@[expose] def corrSize (X : TorusChain) (g : ℕ → StepGrid)
    (Cfree : ℕ → Lattice → Lattice → ℝ) (D : ℕ → LiftStepData n L)
    (μ : Measure (X.LocHistory J n)) (p : ℝ) (a : LiftLabel (X.Grp k) n → ℝ) (i : ℕ) : ℝ :=
  squareNorm μ p (correction X g Cfree D i (siteField (J := J) D a (i+1)))

@[expose] def stepFactor (L : ℕ) (Ke R : ℝ) : ℝ :=
  Ke * Real.sqrt ((2*R)*((L : ℝ)^2*R))

@[expose] def lagFactor (L : ℕ) (Ke R A Bpred Rs Cpre : ℝ) : ℝ :=
  stepFactor L Ke R * (Real.sqrt (8*Rs)*stepFactor L Ke R + A*Bpred + A*Bpred*Cpre)

private theorem continuous_prediction (i m : ℕ) (f : Sites X J n (i+m))
    (hf : ∀ x, Continuous (f x)) (x : X.Grp i) :
    Continuous (liftKernelAct (X.liftPred g Cfree i m) f x) := by
  unfold liftKernelAct
  apply continuous_finsetSum
  intro y _
  change Continuous ((X.liftPred g Cfree i m x y : ℝ) • f y)
  exact (hf y).const_smul _

private theorem future_prediction {l : ℕ} (i m : ℕ) (f : Sites X J n (i+m))
    (hf : ∀ x, Continuous (f x)) (h : ∀ x, X.IsLocFuture l (f x)) (x : X.Grp i) :
    X.IsLocFuture l (liftKernelAct (X.liftPred g Cfree i m) f x) := by
  refine ⟨(continuous_prediction i m f hf x).measurable, ?_⟩
  intro q q' he
  change (∑ y, X.liftPred g Cfree i m x y • f y q) = _
  apply Finset.sum_congr rfl
  intro y _
  rw [(h y).2 he]

omit [IsProbabilityMeasure μ] in
private theorem field_duhamel (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    (i m : ℕ) (hm : i+m ≤ k) :
    siteField (J := J) D a i =
      liftKernelAct (X.liftPred g Cfree i m) (siteField (J := J) D a (i+m)) +
      correctionSum X g Cfree
        (fun j => correction X g Cfree D j (siteField (J := J) D a (j+1))) i m := by
  obtain ⟨Ag,F,κ,hg,hf,ht⟩ := S.tower
  exact duhamel hg hf ht S.compatible _ _ (fun j hj => siteField_step hj a) i m hm

private theorem crude (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    {i : ℕ} (hi : i < k) :
    corrSize X g Cfree D μ p a i ≤ stepFactor L Ke R * spinNoise (b i) * Real.log (b i) *
      gradSize μ p D a (i+1) :=
  correction_crude S.step (by linarith [S.hp]) S.edge_pos.le S.mass_pos.le hi _
    (siteField_continuous D a S.step.smooth (i+1))

omit [IsProbabilityMeasure μ] in
private theorem correction_cont (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    {i : ℕ} (hi : i < k) (x : X.Grp i) :
    Continuous (correction X g Cfree D i (siteField (J := J) D a (i+1)) x) :=
  correction_continuous hi S.step.smooth _ (siteField_continuous D a S.step.smooth _) x

/-- The small-scale remainder of the lagged expansion (L4272–L4274). -/
theorem short_correction (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    {i m : ℕ} (hi : i < k) (hm : i+1+m ≤ k) (hmlag : m ≤ 1+locLag (2*C₁) (b i)) :
    Real.log (b i) * squareNorm μ p (liftSpatialGrad (X.per (i+1)).step
      (correctionSum X g Cfree (fun j => correction X g Cfree D j (siteField (J := J) D a (j+1)))
        (i+1) m)) ≤ Real.sqrt (8*Rs)*stepFactor L Ke R*peak (gradSize μ p D a) k (i+1) := by
  let l := i+1+m
  let G := gradSize μ p D a
  let δ := corrSize X g Cfree D μ p a
  let K := stepFactor L Ke R
  let P := peak G k (i+1)
  let w := correctionSum X g Cfree
    (fun j => correction X g Cfree D j (siteField (J := J) D a (j+1))) (i+1) m
  let N := squareNorm μ p (liftSpatialGrad (X.per (i+1)).step w)
  have hP := peak_nonneg G k (i+1)
  have hKe := S.edge_pos
  have hR := S.mass_pos
  have hRs := S.sum_pos
  have hK : 0 ≤ K := by dsimp [K,stepFactor]; positivity
  have hσ := S.log i hi
  have hb := S.step.strength i hi
  have hclose : ∀ j, i ≤ j → j ≤ l → b i/2 ≤ b j ∧ b j ≤ 2*b i :=
    fun j hij hj => S.close i hi j hij (by dsimp [l] at hj; omega)
  have hshort := short_sum_bound (G := G) (δ := δ) (K := K) (k := k) (i := i) (l := l)
    (by dsimp [l]; omega) hm hb hσ hclose
    (fun j hj => ⟨Real.sqrt_nonneg _, crude a S hj⟩)
    (fun j _ => Real.sqrt_nonneg _)
  have hlen : l-(i+1) = m := by dsimp [l]; omega
  rw [hlen] at hshort
  have hw := correctionSum_bound S.square
    (fun j => correction X g Cfree D j (siteField (J := J) D a (j+1))) (i+1) m hm
    (fun j hj x => continuous_memLp (correction_cont a S (by omega : i+1+j < k) x) _)
  change N^2 ≤ Rs * ∑ j ∈ Finset.range m, δ (i+1+j)^2 at hw
  have hN := hw.trans (mul_le_mul_of_nonneg_left hshort S.sum_pos.le)
  have hbudget : ((l-i : ℕ) : ℝ)*Real.log (b i)^4 ≤ b i :=
    (mul_le_mul_of_nonneg_right
      (show ((l-i : ℕ) : ℝ) ≤ (2+locLag (2*C₁) (b i) : ℕ) by
        exact_mod_cast (show l-i ≤ 2+locLag (2*C₁) (b i) by dsimp [l]; omega))
      (by positivity)).trans (S.short i hi)
  have hbudget' : ((l-i : ℕ) : ℝ)*Real.log (b i)^4*(b i)⁻¹ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right hbudget (by positivity)).trans_eq (mul_inv_cancel₀ hb.ne')
  change Real.log (b i)*N ≤ Real.sqrt (8*Rs)*K*P
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hscaled := mul_le_mul_of_nonneg_left hN (sq_nonneg (Real.log (b i)))
  calc
    _ ≤ (8*Rs*K^2*P^2)*(((l-i : ℕ) : ℝ)*Real.log (b i)^4*(b i)⁻¹) := by
      apply hscaled.trans_eq
      ring
    _ ≤ (8*Rs*K^2*P^2)*1 := mul_le_mul_of_nonneg_left hbudget' (by positivity)
    _ = _ := by ring

omit [IsProbabilityMeasure μ] in
/-- The free remote term has the necessary lag, unless it is already deterministic. -/
private theorem remote_future (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    (i m : ℕ) (h : i+1+m = k ∨ i+2+locLag (2*C₁) (b i) ≤ i+1+m)
    (x : X.Grp (i+1)) :
    X.IsLocFuture (i+2+locLag (2*C₁) (b i))
      (liftKernelAct (X.liftPred g Cfree (i+1) m) (siteField (J := J) D a (i+1+m)) x) := by
  apply future_prediction
  · exact siteField_continuous D a S.step.smooth _
  · intro y
    refine ⟨(siteField_continuous (J := J) D a S.step.smooth _ y).measurable, ?_⟩
    rcases h with h | h
    · intro q q' _
      unfold siteField
      have he (q : X.LocHistory J n) : ∀ j (hj : j = k),
          field D a j q = cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ) hj.symm) a := by
        intro j hj
        subst j
        exact field_terminal D a q
      rw [he q _ h, he q' _ h]
    · intro q q' he
      exact (siteField_future (J := J) D a S.step.smooth _ y).2
        (fun j hj => he j (h.trans hj))

/-- The logarithmic factor is removed using the free remote field and a short correction sum. -/
theorem lagged_correction
    (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    (hpre : ∀ j ≤ k, gradSize μ (2*p) D a j ≤
      Cpre * Real.exp (Cpre*(1+Real.log (B j))^3) * initialSize a)
    {i : ℕ} (hi : i < k) :
    corrSize X g Cfree D μ p a i ≤
      lagFactor L Ke R A Bpred Rs Cpre * spinNoise (b i) * peak (gradSize μ p D a) k (i+1) := by
  let m := min (k-(i+1)) (1+locLag (2*C₁) (b i))
  let l := i+1+m
  have hl : l ≤ k := by dsimp [l,m]; omega
  have hlag : m ≤ 1+locLag (2*C₁) (b i) := min_le_right .. 
  have hremote : l = k ∨ i+2+locLag (2*C₁) (b i) ≤ l := by dsimp [l,m]; omega
  let v := siteField (J := J) D a
  let d := fun j => correction X g Cfree D j (v (j+1))
  let u := liftKernelAct (X.liftPred g Cfree (i+1) m) (v l)
  let w := correctionSum X g Cfree d (i+1) m
  let G := gradSize μ p D a
  let G2 := gradSize μ (2*p) D a
  let P := peak G k (i+1)
  let K := stepFactor L Ke R
  have hKe := S.edge_pos
  have hR := S.mass_pos
  have hA := S.chord_pos
  have hBp := S.pred_pos
  have hRs := S.sum_pos
  have hCp := S.pre_pos
  have hP := peak_nonneg G k (i+1)
  have hK : 0 ≤ K := by dsimp [K, stepFactor]; positivity
  have hnoise := SpinPredictionBounds.noise_pos (S.step.strength i hi)
  have hlog := S.log i hi
  have hu (x : X.Grp (i+1)) : Continuous (u x) :=
    continuous_prediction (i+1) m _ (siteField_continuous D a S.step.smooth l) x
  have hw (x : X.Grp (i+1)) : Continuous (w x) := by
    unfold w correctionSum
    exact continuous_finsetSum _ fun j hj =>
      continuous_prediction (i+1) j _ (correction_cont a S
        (by have := Finset.mem_range.mp hj; dsimp [l] at hl; omega)) x
  have he : v (i+1) = u+w := field_duhamel a S (i+1) m hl
  have hpred : squareNorm μ p (liftSpatialGrad (X.per (i+1)).step u) ≤ Bpred*P := by
    have h := S.square.pred (i+1) m hl (v l) (fun y => continuous_memLp
      (siteField_continuous D a S.step.smooth l y) _)
    change squareNorm μ p (liftSpatialGrad (X.per (i+1)).step u) ≤ Bpred*G l at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (le_peak (G := G) (i := i+1) (j := l) (by dsimp [l]; omega) hl) hBp.le)
  have hpred2 : squareNorm μ (2*p) (liftSpatialGrad (X.per (i+1)).step u) ≤ Bpred*G2 l :=
    S.square2.pred (i+1) m hl _ (fun y => continuous_memLp
      (siteField_continuous D a S.step.smooth l y) _)
  have hrare : Real.exp (-c*Real.log (b i)^5) * G2 l ≤ Cpre*P := by
    have h := mul_le_mul_of_nonneg_left (hpre l hl) (Real.exp_nonneg (-c*Real.log (b i)^5))
    have hI : initialSize a ≤ P := by
      rw [← gradSize_terminal (μ := μ) (p := p) (D := D) a (by linarith [S.hp])]
      exact le_peak (by omega) le_rfl
    refine h.trans ?_
    calc
      _ = Cpre * Real.exp (-c*Real.log (b i)^5 + Cpre*(1+Real.log (B l))^3) *
          initialSize a := by rw [Real.exp_add]; ring
      _ ≤ Cpre * 1 * P := by
        have := S.rare i hi l (by dsimp [l]; omega) hl
        gcongr
        exact Real.sqrt_nonneg _
      _ = _ := by ring
  have hremote_bound := correction_remote S.step (by linarith [S.hp]) hKe.le hR.le
    hA.le hi u hu (remote_future a S i m hremote)
  have hru : squareNorm μ p (correction X g Cfree D i u) ≤
      K*spinNoise (b i)*(A*Bpred*P+A*Bpred*Cpre*P) := by
    refine hremote_bound.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hnoise.le))
    have h₂ := mul_le_mul_of_nonneg_left hpred2
      (show 0 ≤ A*Real.exp (-c*Real.log (b i)^5) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hrare (show 0 ≤ A*Bpred by positivity)
    have h₄ : A*Real.exp (-c*Real.log (b i)^5) *
        squareNorm μ (2*p) (liftSpatialGrad (X.per (i+1)).step u) ≤ A*Bpred*Cpre*P := by
      refine h₂.trans ?_
      convert h₃ using 1 <;> ring
    exact add_le_add (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpred hA.le) h₄
  have hrw : squareNorm μ p (correction X g Cfree D i w) ≤
      K*spinNoise (b i)*(Real.sqrt (8*Rs)*K*P) := by
    refine (correction_crude S.step (by linarith [S.hp]) hKe.le hR.le hi w hw).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (short_correction a S hi hl hlag) (mul_nonneg hK hnoise.le)
  change squareNorm μ p (correction X g Cfree D i (v (i+1))) ≤ _
  rw [he, correction_add]
  refine (squareNorm_add (by linarith [S.hp]) _ _
    (fun x => continuous_memLp (correction_continuous hi S.step.smooth u hu x) _)
    (fun x => continuous_memLp (correction_continuous hi S.step.smooth w hw x) _)).trans ?_
  exact (add_le_add hru hrw).trans_eq (by dsimp [lagFactor,K,P,G]; ring)

/-- Taking the maximum of the squared Duhamel estimate gives the target recurrence. -/
theorem recurrence
    (S : Argument X g Cfree D μ b B k p Ke R A c C₁ Bpred Rs Cpre z)
    (hpre : ∀ j ≤ k, gradSize μ (2*p) D a j ≤
      Cpre * Real.exp (Cpre*(1+Real.log (B j))^3) * initialSize a) :
    ∀ i ≤ k, peak (gradSize μ p D a) k i ^ 2 ≤
      (1+2*Bpred^2+2*Rs*(lagFactor L Ke R A Bpred Rs Cpre)^2)*initialSize a^2 +
      (1+2*Bpred^2+2*Rs*(lagFactor L Ke R A Bpred Rs Cpre)^2) *
        ∑ j ∈ Finset.Ico i k, (b j)⁻¹*peak (gradSize μ p D a) k (j+1)^2 := by
  let G := gradSize μ p D a
  let δ := corrSize X g Cfree D μ p a
  let W := fun j => (b j)⁻¹*peak G k (j+1)^2
  let Q := lagFactor L Ke R A Bpred Rs Cpre
  let Cg := 1+2*Bpred^2+2*Rs*Q^2
  have hRs := S.sum_pos
  have hBp := S.pred_pos
  have hQ : 0 ≤ Q := by
    have := S.edge_pos
    have := S.mass_pos
    have := S.chord_pos
    have := S.pre_pos
    dsimp [Q,lagFactor,stepFactor]
    positivity
  have hW (j : ℕ) (hj : j < k) : 0 ≤ W j := by
    dsimp [W]
    exact mul_nonneg (inv_nonneg.mpr (S.step.strength j hj).le) (sq_nonneg _)
  have hδ (j : ℕ) (hj : j < k) : δ j^2 ≤ Q^2*W j := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (lagged_correction a S hpre hj) 2
    change δ j^2 ≤ (Q*spinNoise (b j)*peak G k (j+1))^2 at h
    simpa only [mul_pow, SpinPredictionBounds.noise_sq (S.step.strength j hj), W,
      mul_assoc] using h
  have hG (i : ℕ) (hi : i ≤ k) : G i^2 ≤ Cg*initialSize a^2 +
      ∑ j ∈ Finset.Ico i k, Cg*W j := by
    let m := k-i
    let l := i+m
    have hl : l = k := by dsimp [l,m]; omega
    let v := siteField (J := J) D a
    let d := fun j => correction X g Cfree D j (v (j+1))
    let u := liftKernelAct (X.liftPred g Cfree i m) (v l)
    let w := correctionSum X g Cfree d i m
    have hv (j : ℕ) (x : X.Grp j) := siteField_continuous (J := J) D a S.step.smooth j x
    have hu (x : X.Grp i) : Continuous (u x) := continuous_prediction i m _ (hv l) x
    have hw (x : X.Grp i) : Continuous (w x) := by
      unfold w correctionSum
      exact continuous_finsetSum _ fun j hj => continuous_prediction i j _
        (correction_cont a S (by have := Finset.mem_range.mp hj; dsimp [m] at this; omega)) x
    have he : v i = u+w := field_duhamel a S i m (by omega)
    have hpred := S.square.pred i m (by omega) (v l)
      (fun x => continuous_memLp (hv l x) _)
    change squareNorm μ p (liftSpatialGrad (X.per i).step u) ≤ Bpred*G l at hpred
    rw [hl, show G k = initialSize a from gradSize_terminal a (by linarith [S.hp])] at hpred
    have hsum := correctionSum_bound S.square d i m (by omega)
      (fun j hj x => continuous_memLp (correction_cont a S (by dsimp [m] at hj; omega) x) _)
    change squareNorm μ p (liftSpatialGrad (X.per i).step w)^2 ≤
      Rs*∑ j ∈ Finset.range m, δ (i+j)^2 at hsum
    have ht : G i ≤ squareNorm μ p (liftSpatialGrad (X.per i).step u) +
        squareNorm μ p (liftSpatialGrad (X.per i).step w) := by
      change squareNorm μ p (liftSpatialGrad (X.per i).step (v i)) ≤ _
      rw [he, grad_add]
      exact squareNorm_add (by linarith [S.hp]) _ _
        (fun e => continuous_memLp ((hu _).sub (hu _)) _)
        (fun e => continuous_memLp ((hw _).sub (hw _)) _)
    have hI : 0 ≤ initialSize a := Real.sqrt_nonneg _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (ht.trans
      (add_le_add_left hpred _)) 2
    change G i^2 ≤ (Bpred*initialSize a +
      squareNorm μ p (liftSpatialGrad (X.per i).step w))^2 at hsq
    have hsum' : ∑ j ∈ Finset.range m, δ (i+j)^2 ≤
        ∑ j ∈ Finset.Ico i k, Q^2*W j := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_le_sum fun j hj => hδ _ (by
        have := Finset.mem_range.mp hj
        dsimp [m] at this
        omega)
    have hterm := hsum.trans (mul_le_mul_of_nonneg_left hsum' hRs.le)
    have hCg₁ : 2*Bpred^2 ≤ Cg := by
      have hnon : 0 ≤ 2*Rs*Q^2 := by positivity
      dsimp [Cg]
      linarith
    have hCg₂ : 2*Rs*Q^2 ≤ Cg := by dsimp [Cg]; linarith [sq_nonneg Bpred]
    calc
      _ ≤ 2*(Bpred*initialSize a)^2 +
          2*squareNorm μ p (liftSpatialGrad (X.per i).step w)^2 := by
        nlinarith only [hsq, sq_nonneg (Bpred*initialSize a -
          squareNorm μ p (liftSpatialGrad (X.per i).step w))]
      _ ≤ 2*Bpred^2*initialSize a^2 + (2*Rs*Q^2)*∑ j ∈ Finset.Ico i k, W j := by
        rw [← Finset.mul_sum] at hterm
        nlinarith only [hterm]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right hCg₁ (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hCg₂ (Finset.sum_nonneg fun j hj =>
            hW j (Finset.mem_Ico.mp hj).2))
  intro i hi
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have h := peak_sq_bound (G := G) (W := fun j => Cg*W j) (k := k)
    (mul_nonneg hCg (sq_nonneg _)) (fun j hj => mul_nonneg hCg (hW j hj)) hG i hi
  rw [← Finset.mul_sum] at h
  exact h

end

end SigmaModel.LiftLag

