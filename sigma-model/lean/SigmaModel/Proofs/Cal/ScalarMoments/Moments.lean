module

public import SigmaModel.Statements.Cal.Assembly
public import SigmaModel.Statements.Cal.Bonds
public import SigmaModel.Proofs.Cal.DeepNorm.General
public import SigmaModel.Proofs.Cal.ScalarRelative.Ratio
public import SigmaModel.Proofs.Cal.ScalarRelative.Proof
public import SigmaModel.Proofs.Spin.Accumulation.Weights
public import SigmaModel.Proofs.Cal.ScalarMoments.Common

/-!
# `CalScalarMoments`: the moments of the block spin after a reverse start at any level
P2:L4992, L5111, from `CalScalarControlled` and `CalBonds`

For a start at `w` the run is restarted at the level `w0` which lies `⌈2 log (2 + b_w)⌉` steps
further along, or at level zero. There the bonds of the start are forgotten and the controlled
estimate gives the moments of all levels up to `w0` with constants uniform in `H`. At level zero
the spin is deterministic in length. The coarser levels are averages of the level `w0`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

namespace CalScalarMoments

/-- The arithmetic of the restart length: the strength after the restart is at most a multiple
of the strength at the start, and its logarithm is below the number of steps. -/
theorem restart_arith {K b b' : ℝ} {lag : ℕ} (hK : 1 ≤ K) (hb : K^2 + 5*K ≤ b)
    (hb'0 : 0 ≤ b') (hb' : b' ≤ K^2*b + K*lag) (hlag : (lag : ℝ) ≤ 2*logScale b + 1) :
    b' ≤ (K^2 + 5*K)*b ∧ (2*logScale b ≤ lag → logScale b' ≤ lag) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hb1 : 1 ≤ b := by linarith
  have hlog : logScale b ≤ b + 1 := by
    unfold logScale
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + b by linarith)
    linarith
  have h3 : K*lag ≤ K*(2*b + 3) := mul_le_mul_of_nonneg_left (by linarith) hK0
  have h4 : K*3 ≤ K*3*b := le_mul_of_one_le_right (by positivity) hb1
  refine ⟨by linarith, fun h => ?_⟩
  have h5 : (K^2 + 5*K)*b ≤ b*b := mul_le_mul_of_nonneg_right hb (by linarith)
  have h6 : 2 + b' ≤ (2 + b)^2 := by
    linear_combination hb' + h3 + h4 + h5 + 4*hb1
  have h7 : logScale b' ≤ 2*logScale b := by
    unfold logScale
    have := Real.log_le_log (by linarith) h6
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  exact h7.trans h

/-- The point mass at a field of the closed support is a supported law. -/
theorem supported_dirac {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {w : Fin (s.J+1)} {V : Level s true w} (hV : V ∈ levelSupport D r.t true w) :
    Cal.Supported (Measure.dirac V) (levelSupport D r.t true w) := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' V (s := (levelSupport D r.t true w)ᶜ)
    isClosed_closure.measurableSet.compl]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hV) _

/-- The run restarted from a point mass is the run given that field. -/
theorem restart_dirac {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) (w : Fin (s.J+1)) (V : Level s true w) :
    E.restart w (Measure.dirac V) = E.givenV w V := by
  have := CalScalarLong.isMarkov_givenV hE w
  exact Measure.dirac_bind (Kernel.measurable _) V

/-- At level zero the block spin has the length `β^ν`. -/
theorem lp_level_zero {s : Schedule} {hs : s.Valid} (μ : Measure (Run s true))
    [IsProbabilityMeasure μ] (p : ℝ≥0) (y : s.LevelSite true 0) :
    MemLp (fun z : Run s true => z.X hs 0 y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => z.X hs 0 y) ≤ s.β ^ spinNu s.n 1 := by
  have hb : ∀ᵐ z ∂μ, ‖z.X hs 0 y‖ ≤ s.β ^ spinNu s.n 1 :=
    Filter.Eventually.of_forall fun z => norm_X_le z 0 y
  have hm := (measurable_X (hs := hs) 0 y).aestronglyMeasurable (μ := μ)
  refine ⟨MemLp.of_bound hm _ hb, ?_⟩
  unfold euclidLp
  refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (beta_pos hs).le _) ?_
  refine (eLpNorm_le_of_ae_bound hm hb).trans ?_
  simp

/-- The block spins of a coarser level are averages of those of a finer one. -/
theorem lp_coarser {s : Schedule} {hs : s.Valid} (μ : Measure (Run s true)) {p : ℝ≥0}
    (hp : 1 ≤ p) {w0 i : Fin (s.J+1)} (hw : w0 ≤ i) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, MemLp (fun z : Run s true => z.X hs w0 x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => z.X hs w0 x) ≤ c) (y : s.LevelSite true i) :
    MemLp (fun z : Run s true => z.X hs i y) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => z.X hs i y) ≤ c := by
  have heq : (fun z : Run s true => z.X hs i y) =
      fun z => average s hs true w0 i (fun x => z.X hs w0 x) y := by
    funext z
    unfold Run.X
    rw [CalScalarLong.average_trans (hs := hs) (Fin.zero_le w0) hw]
    let T : Amb s.n →L[ℝ] Amb s.n := s.β ^ spinNu s.n 1 • ContinuousLinearMap.id ℝ (Amb s.n)
    exact (CalScalarLong.average_clm (hs := hs) T w0 i _ y).symm
  rw [heq]
  exact CalScalarRelative.average_lp hs w0 i μ hp (fun z x => z.X hs w0 x) hc h y

/-- A controlled estimate of `U - v` bounds the block spin by the power of the strength. -/
theorem lp_of_controlled {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (μ : Measure (Run s true)) [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (i : Fin (s.J+1)) (x : s.LevelSite true i) (hb : 1 ≤ D.b i.val) {C : ℝ} (hC : 0 ≤ C)
    (h : MemLp (fun z : Run s true => z.U D i x - (z.v i x : Amb s.n)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => z.U D i x - (z.v i x : Amb s.n)) ≤ C * spinNoise (D.b i.val)) :
    MemLp (fun z : Run s true => z.X hs i x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => z.X hs i x) ≤ (C + 1) * D.b i.val ^ spinNu s.n 1 := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  set c := D.b i.val ^ spinNu s.n 1 with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (one_pos.trans_le hb) _
  set W : Run s true → Amb s.n := fun z => z.U D i x - (z.v i x : Amb s.n) with hW
  set V : Run s true → Amb s.n := fun z => (z.v i x : Amb s.n) with hV
  have hVm : AEStronglyMeasurable V μ := by
    have : Measurable V := by
      unfold V Run.v
      fun_prop
    exact this.aestronglyMeasurable
  have hV1 : ∀ z, ‖V z‖ = 1 := fun z => norm_eq_of_mem_sphere _
  have hVlp : MemLp V (p : ℝ≥0∞) μ := MemLp.of_bound hVm 1 (.of_forall fun z => (hV1 z).le)
  have hVn : (eLpNorm V (p : ℝ≥0∞) μ).toReal ≤ 1 := by
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    refine (eLpNorm_le_of_ae_bound hVm (C := 1) (.of_forall fun z => (hV1 z).le)).trans ?_
    simp
  have heq : (fun z : Run s true => z.X hs i x) = c • (W + V) := by
    funext z
    simp only [W, V, Pi.smul_apply, Pi.add_apply, sub_add_cancel]
    unfold Run.U
    rw [Real.rpow_neg (zero_le_one.trans hb), ← hc, smul_inv_smul₀ hc0.ne']
  have hWlp : MemLp W (p : ℝ≥0∞) μ := h.1
  rw [heq]
  refine ⟨(hWlp.add hVlp).const_smul c, ?_⟩
  have hnoise : spinNoise (D.b i.val) ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hWn : (eLpNorm W (p : ℝ≥0∞) μ).toReal ≤ C := h.2.trans (mul_le_of_le_one_right hC hnoise)
  have htri : (eLpNorm (W + V) (p : ℝ≥0∞) μ).toReal ≤ C + 1 := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hWlp.eLpNorm_ne_top, hVlp.eLpNorm_ne_top⟩)
      (eLpNorm_add_le (μ := μ) (f := W) (g := V) hp1)
    rw [ENNReal.toReal_add hWlp.eLpNorm_ne_top hVlp.eLpNorm_ne_top] at h1
    exact h1.trans (add_le_add hWn hVn)
  unfold euclidLp
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hc0.le,
    mul_comm (C + 1)]
  exact mul_le_mul_of_nonneg_left htri hc0.le

/-- The levels up to the restart level: the controlled estimate applies after the restart. -/
theorem lp_below {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) {p : ℝ≥0} (hp : 1 ≤ p)
    {Cp : ℝ≥0 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hctl : ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
      Cal.Supported ν (levelSupport D r.t true w) →
      (∀ q : ℝ≥0, 1 ≤ q → bondLp true w hs (E.restart w ν) q ≤ Cp q * spinNoise (D.b w.val)) →
      ∀ i : Fin (s.J+1), i ≤ w →
      fieldLpLe (E.restart w ν) p (fun z x => z.U D i x - (z.v i x : Amb s.n))
        (C * spinNoise (D.b i.val)))
    (w0 w : Fin (s.J+1)) (hw : w0 ≤ w) (V : Level s true w)
    (hV : V ∈ levelSupport D r.t true w)
    (hbonds : ∀ q : ℝ≥0, 1 ≤ q →
      bondLp true w0 hs (E.givenV w V) q ≤ Cp q * spinNoise (D.b w0.val))
    (i : Fin (s.J+1)) (hi : i ≤ w0) (hb : 1 ≤ D.b i.val) (x : s.LevelSite true i) :
    MemLp (fun z : Run s true => z.X hs i x) (p : ℝ≥0∞) (E.givenV w V) ∧
      euclidLp (E.givenV w V) p (fun z => z.X hs i x) ≤
        (C + 1) * D.b i.val ^ spinNu s.n 1 := by
  have hres := restart_dirac hE w V
  have hsupp := supported_dirac hV
  set lam := (E.restart w (Measure.dirac V)).map (Run.v w0) with hlam
  have hlams : Cal.Supported lam (levelSupport D r.t true w0) :=
    supported_level hE w0 w hw _ hsupp
  have := hlams.1
  have htr : ∀ (F : Type) [NormedAddCommGroup F] (f : Prefix s true w0 → F),
      StronglyMeasurable f → ∀ q : ℝ≥0∞,
      eLpNorm (fun z => f (Run.prefix w0 z)) q (E.givenV w V) =
        eLpNorm (fun z => f (Run.prefix w0 z)) q (E.restart w0 lam) := by
    intro F _ f hf q
    rw [← hres]
    exact eLpNorm_restart hE w0 w hw _ hsupp f hf q
  have hbond : ∀ q : ℝ≥0, 1 ≤ q →
      bondLp true w0 hs (E.restart w0 lam) q ≤ Cp q * spinNoise (D.b w0.val) := by
    intro q hq
    refine le_of_eq_of_le ?_ (hbonds q hq)
    have := s.levelNeZero hs true w0
    unfold bondLp
    refine iSup_congr fun e => ?_
    let f : Prefix s true w0 → ℝ := fun a => chord (a.2 ⟨w0, le_rfl⟩) e
    have hf : StronglyMeasurable f := by
      have h1 : Continuous fun a : Prefix s true w0 => a.2 ⟨w0, le_rfl⟩ :=
        (continuous_apply (A := fun k : {k : Fin (s.J+1) // k ≤ w0} => Level s true k.val)
          ⟨w0, le_rfl⟩).comp continuous_snd
      have h2 : Continuous fun q : Level s true w0 => chord q e := by
        unfold chord Level
        fun_prop
      exact (h2.comp h1).stronglyMeasurable
    exact congrArg ENNReal.toReal (htr ℝ f hf q).symm
  have hU := hctl w0 lam hlams hbond i hi x
  have := isProbability_restart hE w0 lam
  have hX := lp_of_controlled (E.restart w0 lam) hp i x hb hC hU
  let g : Prefix s true w0 → Amb s.n := fun a =>
    s.β ^ spinNu s.n 1 • average s hs true 0 i (fun x => (a.1 x : Amb s.n)) x
  have hg : StronglyMeasurable g :=
    ((continuous_micro (hs := hs) i x).comp continuous_fst).stronglyMeasurable
  have heq : eLpNorm (fun z : Run s true => z.X hs i x) (p : ℝ≥0∞) (E.givenV w V) =
      eLpNorm (fun z => z.X hs i x) (p : ℝ≥0∞) (E.restart w0 lam) := htr (Amb s.n) g hg p
  constructor
  · rw [memLp_iff, heq]
    exact hX.1.eLpNorm_lt_top
  · unfold euclidLp
    rw [heq]
    exact hX.2

/-- The statement for one choice of rules, with the constants of the parts. -/
theorem of_parts {r : Cal.Rules} (hr : r.Valid)
    (hc : ∃ H₀ : ℝ, 1 ≤ H₀ ∧
      ∀ Cp : ℝ≥0 → ℝ, (∀ p ≥ 1, 0 < Cp p) →
      ∀ p : ℝ≥0, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      ∀ E : Reference D true, E.Valid r →
      ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
        Cal.Supported ν (levelSupport D r.t true w) →
        let μ := E.restart w ν
        (∀ q : ℝ≥0, 1 ≤ q → bondLp true w hs μ q ≤ Cp q * spinNoise (D.b w.val)) →
        ∀ i : Fin (s.J+1), i ≤ w →
        fieldLpLe μ p (fun z x => z.U D i x - (z.v i x : Amb s.n))
          (C * spinNoise (D.b i.val)))
    (hb : ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p →
      ∃ C : ℝ, 0 < C ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
      ∀ E : Reference D true, E.Valid r →
      ∀ (w : Fin (s.J+1)) (ν : Measure (Level s true w)),
        Cal.Supported ν (levelSupport D r.t true w) →
      let μ := E.restart w ν
      (∀ i : Fin (s.J+1), i ≤ w →
        bondLp true i hs μ p ≤ C*spinNoise (D.b i.val) +
          (1/2 : ℝ)^(w.val-i.val)*bondLp true w hs μ p) ∧
      ∀ i : Fin s.J, i.succ ≤ w →
        let g := s.grid hs true i
        fieldLpLe μ p (fun z (x : g.X) =>
          (z.v i.castSucc x : Amb s.n) - (z.v i.succ (g.index x) : Amb s.n))
          (C*(spinNoise (D.b (i.val+1 : ℕ)) + bondLp true i.succ hs μ p))) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ p : ℝ≥0, 1 ≤ p →
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (w : Fin (s.J+1)) (V : Level s true w), V ∈ levelSupport D r.t true w →
    ∀ i : Fin (s.J+1),
      fieldLpLe (E.givenV w V) p (fun z x => z.X hs i x)
        (C * (D.b (min i.val w.val : ℕ)) ^ spinNu s.n 1) := by
  obtain ⟨Hc, hHc, hc⟩ := hc
  obtain ⟨Hb, -, hb⟩ := hb
  set K : ℝ := max r.CL 1 with hKdef
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := one_pos.trans_le hK
  set A : ℝ := K^2 + 5*K with hA
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hA1 : 1 ≤ A := by linarith
  refine ⟨max Hc (max Hb A), hHc.trans (le_max_left _ _), fun p hp => ?_⟩
  choose Cb hCb hbond using hb
  let Cp : ℝ≥0 → ℝ := fun q => if h : 1 ≤ q then Cb q h + 2 else 1
  have hCp : ∀ q ≥ 1, 0 < Cp q := fun q hq => by
    simp only [Cp, dite_eq_left hq]
    linarith [hCb q hq]
  obtain ⟨Cc, hCc, hc⟩ := hc Cp hCp p hp
  refine ⟨(Cc + 1) * A * K^2, by positivity, fun s hs D hH E hE w V hV i y => ?_⟩
  have hHc' : Hc ≤ s.H := (le_max_left _ _).trans hH
  have hHb' : Hb ≤ s.H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHA : A ≤ s.H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlow, hup⟩ := CalProductRatio.clock_compare D hclock (CalProductRatio.CL_pos hr)
    (by linarith)
  have hbH : ∀ k ≤ s.J, A ≤ D.b k := fun k hk => hHA.trans (hclock.2.2.1 k hk)
  have hb1 : ∀ k ≤ s.J, 1 ≤ D.b k := fun k hk => hA1.trans (hbH k hk)
  have hb0 : ∀ k ≤ s.J, 0 ≤ D.b k := fun k hk => zero_le_one.trans (hb1 k hk)
  obtain ⟨hνlow, hν1⟩ := SpinAccumulation.nu_range hs.1
  have hν0 : 0 ≤ spinNu s.n 1 := by linarith
  have hwJ : w.val ≤ s.J := Nat.lt_succ_iff.mp w.isLt
  have := CalScalarLong.isMarkov_givenV hE w
  -- the restart level
  set lag : ℕ := ⌈2 * logScale (D.b w.val)⌉₊ with hlag
  let w0 : Fin (s.J+1) := ⟨w.val - lag, by omega⟩
  have hw0 : w0 ≤ w := Nat.sub_le _ _
  have hw0v : w0.val = w.val - lag := rfl
  have hw0J : w0.val ≤ s.J := by omega
  have hlog0 : 0 ≤ logScale (D.b w.val) :=
    Real.log_nonneg (by linarith [hb1 w.val hwJ])
  have hlag1 : (lag : ℝ) ≤ 2 * logScale (D.b w.val) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hlag2 : 2 * logScale (D.b w.val) ≤ lag := Nat.le_ceil _
  have hstep : D.b w0.val ≤ K^2 * D.b w.val + K * lag := by
    have h1 : ((s.J - w0.val : ℕ) : ℝ) ≤ (s.J - w.val : ℕ) + lag := by
      exact_mod_cast (show s.J - w0.val ≤ (s.J - w.val) + lag by omega)
    have h2 : s.H + (s.J - w.val : ℕ) ≤ K * D.b w.val := by
      have := (div_le_iff₀ hK0).mp (hlow w.val hwJ)
      linarith
    refine (hup w0.val hw0J).trans ?_
    rw [sq, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
  obtain ⟨hA', hlogw0⟩ := restart_arith hK (hbH w.val hwJ) (hb0 w0.val hw0J) hstep hlag1
  -- the levels up to the restart level
  have hbelow : ∀ k : Fin (s.J+1), k ≤ w0 → ∀ x : s.LevelSite true k,
      MemLp (fun z : Run s true => z.X hs k x) (p : ℝ≥0∞) (E.givenV w V) ∧
        euclidLp (E.givenV w V) p (fun z => z.X hs k x) ≤
          (Cc + 1) * D.b k.val ^ spinNu s.n 1 := by
    intro k hk x
    by_cases h0 : w0.val = 0
    · have hk0 : k = 0 := Fin.ext (by
        have : k.val ≤ w0.val := hk
        simp only [Fin.val_zero]
        omega)
      subst hk0
      have hβ : D.b (0 : Fin (s.J+1)).val = s.β := hclock.1.2.1
      have h := lp_level_zero (hs := hs) (E.givenV w V) p x
      refine ⟨h.1, h.2.trans ?_⟩
      rw [hβ]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (beta_pos hs).le _) (by linarith)
    · have hdiff : w.val - w0.val = lag := by omega
      refine lp_below hE hp hCc.le (hc s hs D hHc' E hE) w0 w hw0 V hV
        (fun q hq => ?_) k hk (hb1 k.val (Nat.lt_succ_iff.mp k.isLt)) x
      have h := (hbond q hq s hs D hHb' E hE w _ (supported_dirac hV)).1 w0 hw0
      rw [restart_dirac hE w V, hdiff] at h
      have h2 := CalDeepNorm.bondLp_le_two (hs := hs) w (E.givenV w V) q
      have h3 : (1/2 : ℝ)^lag ≤ spinNoise (D.b w0.val) :=
        CalDeepNorm.half_pow_le_spinNoise (by linarith [hb1 w0.val hw0J]) (hlogw0 hlag2)
      have h4 : (1/2 : ℝ)^lag * bondLp true w hs (E.givenV w V) q ≤
          spinNoise (D.b w0.val) * 2 :=
        mul_le_mul h3 h2 (Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      simp only [Cp, dite_eq_left hq]
      linarith
  -- the comparison of the strengths
  have hmin : min i.val w.val ≤ s.J := by omega
  have hbmin : 0 ≤ D.b (min i.val w.val : ℕ) := hb0 _ hmin
  have hpow : 0 ≤ D.b (min i.val w.val : ℕ) ^ spinNu s.n 1 := Real.rpow_nonneg hbmin _
  have hscale : ∀ {x z c : ℝ}, 0 ≤ x → 0 ≤ z → 1 ≤ c → x ≤ c * z →
      x ^ spinNu s.n 1 ≤ c * z ^ spinNu s.n 1 := by
    intro x z c hx hz hc1 hxz
    refine (Real.rpow_le_rpow hx hxz hν0).trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hc1) hz]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz _)
    exact (Real.rpow_le_rpow_of_exponent_le hc1 hν1).trans_eq (Real.rpow_one c)
  have hC1 : 0 ≤ Cc + 1 := by linarith
  by_cases hi : i ≤ w0
  · have hiw : i.val ≤ w.val := hi.trans hw0
    have hm : min i.val w.val = i.val := min_eq_left hiw
    have h := hbelow i hi y
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hm] at hpow ⊢
    refine mul_le_mul_of_nonneg_right ?_ hpow
    exact (le_mul_of_one_le_right hC1 hA1).trans
      (le_mul_of_one_le_right (mul_nonneg hC1 (by linarith)) hK2)
  · have h := lp_coarser (hs := hs) (E.givenV w V) hp (le_of_not_ge hi)
      (mul_nonneg hC1 (Real.rpow_nonneg (hb0 w0.val hw0J) _)) (hbelow w0 le_rfl) y
    refine ⟨h.1, h.2.trans ?_⟩
    have h1 : D.b w0.val ^ spinNu s.n 1 ≤ A * D.b w.val ^ spinNu s.n 1 :=
      hscale (hb0 _ hw0J) (hb0 _ hwJ) hA1 hA'
    have h2 : D.b w.val ≤ K^2 * D.b (min i.val w.val : ℕ) := by
      have h3 : s.H + (s.J - w.val : ℕ) ≤ s.H + (s.J - min i.val w.val : ℕ) := by
        have : ((s.J - w.val : ℕ) : ℝ) ≤ (s.J - min i.val w.val : ℕ) := by
          exact_mod_cast (show s.J - w.val ≤ s.J - min i.val w.val by omega)
        linarith
      have h4 : s.H + (s.J - min i.val w.val : ℕ) ≤ K * D.b (min i.val w.val : ℕ) := by
        have := (div_le_iff₀ hK0).mp (hlow _ hmin)
        linarith
      refine (hup w.val hwJ).trans ?_
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h3.trans h4) hK0.le
    have h5 := hscale (hb0 _ hwJ) hbmin hK2 h2
    refine (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left h5 (by linarith))) hC1).trans_eq ?_
    ring

end CalScalarMoments

/-- The universal reverse-start moment bound, P2:L4992 and L5111, from the controlled
approximation and the bond bounds. -/
theorem CalScalarMoments.proof_of (controlled : CalScalarControlled.Stmt)
    (bonds : CalBonds.Stmt) : CalScalarMoments.Stmt := by
  unfold CalScalarControlled.Stmt at controlled
  unfold CalBonds.Stmt at bonds
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and controlled bonds)
  intro r hr h
  exact CalScalarMoments.of_parts hr h.1 h.2

end SigmaModel
