module

public import SigmaModel.Proofs.Step.DiskHolomorphic.Series
public import SigmaModel.Proofs.Step.FoldTerm.Proof
public import SigmaModel.Proofs.Exp.MarkedJet.Smooth
public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! Smooth jets of the restored list (L7005–L7021, L7030). -/

public section

namespace SigmaModel.DiskHolomorphic

open Classical Filter
open scoped Topology

variable {n : ℕ} {G : Type} [AddCommGroup G]

private theorem axis_smooth (T : Periods G) (μ : Fin 2) (Y : Lattice)
    (V : Config G n) {j r : ℕ} (A : Fin j → G → Skew n) :
    ContDiff ℝ r (fun t => (axisSquare μ Y
      (fun x => rotateSpins A t V (T.proj x)) : ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  unfold tangAt tang
  have h (x : Site 0 0) : ContDiff ℝ r (fun t =>
      (Periods.plane.extend (fun y => rotateSpins A t V (T.proj y)) x : Amb n)) := by
    exact MarkedJets.rotation_smooth A V (T.proj (Periods.plane.proj (toLattice x)))
  have ht (x : Site 0 0) := (h x).sub (((h (toPlane Y)).inner ℝ (h x)).smul (h (toPlane Y)))
  exact (((ht (toPlane Y + step 0 0 μ)).norm_sq ℝ).add
    ((ht (toPlane Y - step 0 0 μ)).norm_sq ℝ)).div_const 4

private theorem eventually_short (T : Periods G) {u : ℝ} (V : Config G n)
    (E : Finset (EdgeOf G)) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * u)
    {j : ℕ} (A : Fin j → G → Skew n) :
    ∀ᶠ t : Fin j → ℝ in 𝓝 0, ∀ e ∈ E, ‖T.diff (rotateSpins A t V) e‖ < 4 * u := by
  classical
  apply (Filter.eventually_all_finset E).mpr
  intro e he
  have hc : Continuous (fun t : Fin j → ℝ => ‖T.diff (rotateSpins A t V) e‖) := by
    unfold Periods.diff
    exact ((MarkedJets.rotation_smooth (r := 0) A V _).continuous.sub
      (MarkedJets.rotation_smooth (r := 0) A V _).continuous).norm
  have hzero : ‖T.diff (rotateSpins A 0 V) e‖ < 4 * u := by
    simpa [LogSmooth.rotation_zero] using hV e he
  exact hc.continuousAt (x := 0) |>.eventually (Iio_mem_nhds hzero)

/-- Fixed spin smoothness of the counterterm fold, from absolute scalar tests and the
regular folds of energy and nominal polynomials. -/
theorem fold_counter_smooth {R : Restoration ℂ n} {T : Periods G}
    (hraw : R.RawTestsSummable)
    (henergy : ∀ Y μ, Summable (fun p : Finset Lattice × Finset (EdgeOf Lattice) =>
      ‖R.testSlope μ Y (R.energyRaw Y p.1 p.2)‖))
    (Y : G) (P : Finset G) (E : Finset (EdgeOf G))
    (V : Config G n) (hV : ∀ e ∈ E, ‖T.diff V e‖ < 4 * R.u)
    {j r : ℕ} (A : Fin j → G → Skew n)
    (he : ContDiffAt ℝ r (fun t => T.foldTerms R.energyRaw Y P E (rotateSpins A t V)) 0)
    (hp : ContDiffAt ℝ r (fun t => T.foldTerms (R.polyRaw R.strength) Y P E
      (rotateSpins A t V)) 0)
    (hes : ∀ V : Config G n, (∀ e ∈ E, ‖T.diff V e‖ < 4 * R.u) →
      Summable (fun p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E} =>
        ‖R.energyRaw (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x))‖))
    (hps : ∀ V : Config G n, (∀ e ∈ E, ‖T.diff V e‖ < 4 * R.u) →
      Summable (fun p : {p : Finset Lattice × Finset (EdgeOf Lattice) //
        p.1.image T.proj = P ∧ p.2.image T.projEdge = E} =>
        ‖R.polyRaw R.strength (T.lift Y) p.1.1 p.1.2 (fun x => V (T.proj x))‖)) :
    ContDiffAt ℝ r (fun t => T.foldTerms R.counter Y P E (rotateSpins A t V)) 0 := by
  let I := {p : Finset Lattice × Finset (EdgeOf Lattice) //
    p.1.image T.proj = P ∧ p.2.image T.projEdge = E}
  let y := T.lift Y
  let c (p : I) := R.testValue (R.raw y p.1.1 p.1.2)
  let s (μ : Fin 2) (p : I) := R.slopeRest μ y p.1.1 p.1.2
  let a (μ : Fin 2) (W : Config G n) := (axisSquare μ y (fun x => W (T.proj x)) : ℂ)
  have hc : Summable c := ((hraw y).1.subtype _).of_norm
  have hs (μ : Fin 2) : Summable (s μ) :=
    (((hraw y).2 μ).subtype _).of_norm.sub
      (((henergy y μ).subtype _).of_norm.mul_left R.shift)
  let g (t : Fin j → ℝ) := (∑' p, c p) +
    ∑ μ, (∑' p, s μ p) * a μ (rotateSpins A t V) +
    R.shift * T.foldTerms R.energyRaw Y P E (rotateSpins A t V) +
    T.foldTerms (R.polyRaw R.strength) Y P E (rotateSpins A t V)
  have hg : ContDiffAt ℝ r g 0 :=
    ((contDiffAt_const.add (ContDiffAt.sum fun μ _ =>
      contDiffAt_const.mul (axis_smooth T μ y V A).contDiffAt)).add
      (contDiffAt_const.mul he)).add hp
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_short T V E hV A] with t ht
  let W := rotateSpins A t V
  let en (p : I) := R.energyRaw y p.1.1 p.1.2 (fun x => W (T.proj x))
  let pol (p : I) := R.polyRaw R.strength y p.1.1 p.1.2 (fun x => W (T.proj x))
  have hen : Summable en := (hes W ht).of_norm
  have hpol : Summable pol := (hps W ht).of_norm
  have hsum : Summable (fun p : I => ∑ μ, s μ p * a μ W) :=
    summable_sum fun μ _ => (hs μ).mul_right _
  have hmul := hen.mul_left R.shift
  change (∑' p, (c p + (∑ μ, s μ p * a μ W) + R.shift * en p + pol p)) =
    (∑' p, c p) + (∑ μ, (∑' p, s μ p) * a μ W) +
      R.shift * (∑' p, en p) + (∑' p, pol p)
  rw [((hc.add hsum).add hmul).tsum_add hpol, (hc.add hsum).tsum_add hmul,
    hc.tsum_add hsum, tsum_mul_left,
    Summable.tsum_finsetSum (fun μ _ => (hs μ).mul_right _)]
  simp only [tsum_mul_right]

variable {U : Set ℂ} {T : Periods G} {u : ℝ} {r M : ℕ}

private theorem sub_jets {F H : ℂ → TermFamily ℂ n G}
    (hF : DiskSmoothJets T u r U F) (hH : DiskSmoothJets T u r U H)
    (hsF : ∀ z ∈ U, ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ j (A : Fin j → G → Skew n),
        ContDiffAt ℝ r (fun t => F z Y P E (rotateSpins A t V)) 0)
    (hsH : ∀ z ∈ U, ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ j (A : Fin j → G → Skew n),
        ContDiffAt ℝ r (fun t => H z Y P E (rotateSpins A t V)) 0) :
    DiskSmoothJets T u r U (fun z => F z - H z) := by
  intro Y P E V hV j hj A
  refine ((hF Y P E V hV j hj A).sub (hH Y P E V hV j hj A)).congr ?_
  intro z hz
  exact DFunLike.congr_fun
    (iteratedFDeriv_sub_apply (hsF z hz Y P E V hV j A |>.of_le (by exact_mod_cast hj))
      (hsH z hz Y P E V hV j A |>.of_le (by exact_mod_cast hj))) _

/-- A finite gather preserves holomorphy of the tested jets if the constituent
rotation pullbacks are smooth. -/
theorem gather_jets {F : ℂ → TermFamily ℂ n G}
    (hF : DiskSmoothJets T u r U F)
    (hsF : ∀ z ∈ U, ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ j (A : Fin j → G → Skew n),
        ContDiffAt ℝ r (fun t => F z Y P E (rotateSpins A t V)) 0) :
    DiskSmoothJets T u r U (fun z => (F z).gather T M) := by
  intro Y P E V hV j hj A
  by_cases hsub : P ⊆ T.ball M Y ∧ E ⊆ T.bondsIn (T.ball M Y)
  · by_cases heq : P = T.ball M Y ∧ E = T.bondsIn (T.ball M Y)
    · simp only [TermFamily.gather, ite_eq_left hsub, ite_eq_left heq]
      have he : ∀ Z ∈ (T.bondsIn (T.ball M Y)).powerset,
            ∀ e ∈ Z, ‖T.diff V e‖ < 4 * u := fun Z hZ e he =>
          hV e (heq.2.symm ▸ Finset.mem_powerset.mp hZ he)
      refine (DifferentiableOn.fun_sum (u := (T.ball M Y).powerset) fun Q _ =>
        DifferentiableOn.fun_sum (u := (T.bondsIn (T.ball M Y)).powerset) fun Z hZ =>
          hF Y Q Z V (he Z hZ) j hj A).congr ?_
      intro z hz
      have hs (Q : Finset G) (Z : Finset (EdgeOf G))
          (hZ : Z ∈ (T.bondsIn (T.ball M Y)).powerset) :
          ContDiffAt ℝ j (fun t => F z Y Q Z (rotateSpins A t V)) 0 :=
        (hsF z hz Y Q Z V (he Z hZ) j A).of_le (by exact_mod_cast hj)
      rw [iteratedFDeriv_fun_sum_apply (fun Q _ => ContDiffAt.sum fun Z hZ => hs Q Z hZ),
        sum_apply]
      apply Finset.sum_congr rfl
      intro Q _
      rw [iteratedFDeriv_fun_sum_apply (fun Z hZ => hs Q Z hZ), sum_apply]
    · simp only [TermFamily.gather, ite_eq_left hsub, ite_eq_right heq,
        iteratedFDeriv_fun_zero, Pi.zero_apply, zero_apply]
      exact differentiableOn_const _
  · simpa only [TermFamily.gather, ite_eq_right hsub] using hF Y P E V hV j hj A

theorem restored_smooth_jets {D : ℂ → BulkPart ℂ n} {X₀ : StepData}
    {e v : Amb n} (h : IsFrame e v) {F : ℂ → TermFamily ℂ n G}
    (hF : DiskSmoothJets T X₀.u' r U F)
    (hC : DiskSmoothJets T X₀.u' r U (fun z => T.foldTerms (X₀.restoration (D z) h).counter))
    (hsF : ∀ z ∈ U, ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * X₀.u') →
      ∀ j (A : Fin j → G → Skew n),
        ContDiffAt ℝ r (fun t => F z Y P E (rotateSpins A t V)) 0)
    (hsC : ∀ z ∈ U, ∀ Y P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * X₀.u') →
      ∀ j (A : Fin j → G → Skew n),
        ContDiffAt ℝ r (fun t => T.foldTerms (X₀.restoration (D z) h).counter Y P E
          (rotateSpins A t V)) 0) :
    DiskSmoothJets T X₀.u' r U (fun z => (X₀.restoration (D z) h).smoothOn T (F z)) := by
  apply gather_jets (sub_jets hF hC hsF hsC)
  intro z hz Y P E V hV j A
  exact (hsF z hz Y P E V hV j A).sub (hsC z hz Y P E V hV j A)

theorem split_jets {F : ℂ → TermFamily ℂ n G}
    (hF : DiskSmoothJets T u r U F) (w : ℝ) (small : Bool) :
    DiskSmoothJets T u r U (fun z => splitRestoredTerms T w small (F z)) := by
  intro Y P E V hV j hj A
  by_cases hp : T.HasSmallLift w P ↔ small = true
  · simpa only [splitRestoredTerms, ite_eq_left hp] using hF Y P E V hV j hj A
  · simp only [splitRestoredTerms, ite_eq_right hp, iteratedFDeriv_fun_zero, Pi.zero_apply,
      zero_apply]
    exact differentiableOn_const _

end SigmaModel.DiskHolomorphic




