module

public import SigmaModel.Proofs.Cal.ScalarShort.Fluctuation
public import SigmaModel.Proofs.Cal.ScalarShort.BoundaryLp
public import SigmaModel.Proofs.Cal.MeanStep.Proof
public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Stiff.Inverse.Proof
public import SigmaModel.Statements.Cal.ScalarSteps

/-!
# CalScalarShort, P2:L5023–5039

The defect splits into a centered conditional fluctuation, the conditional prediction
error, the wrapped boundary contribution, and the deterministic ratio correction.
-/

public section

namespace SigmaModel.CalScalarShort

open Compact Stiff Cal MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

private theorem smaller_level_bond {p : ℝ≥0} (hp : 1 ≤ p) {w : Fin (s.J+1)}
    {ν : Measure (Level s true w)} {Cp : ℝ≥0 → ℝ}
    (hstart : ControlledStart E r Cp w ν) (hCp : 0 ≤ Cp p)
    (hE : E.Valid r) (i : Fin s.J) (hiw : i.succ ≤ w) {Cb : ℝ}
    (hB : bondLp true i.succ hs (E.restart w ν) p ≤
      Cb*spinNoise (D.b i.succ.val) + (1/2 : ℝ)^(w.val-i.succ.val) *
        bondLp true w hs (E.restart w ν) p) (e : Bond (s.sideAt true i.succ)) :
    euclidLp (E.restart w ν) p (fun v => chord (v.v i.succ) e) ≤
      (Cb+Cp p)*spinNoise (D.b i.succ.val) := by
  let := s.levelNeZero hs true i.succ
  have hclock := hE.1.2.2.2.2.2.2.2.2.2.1
  have hw : w.val ≤ s.J := Nat.lt_succ_iff.mp w.isLt
  have hwi : i.succ.val ≤ w.val := hiw
  have hn : i.succ.val + (w.val-i.succ.val) = w.val := Nat.add_sub_of_le hwi
  have hN := CalMeanStep.half_pow_noise_le hclock.1.2.2.1 hclock.1.2.2.2 i.succ.val
    (w.val-i.succ.val) (hn.trans_le hw)
  rw [hn] at hN
  have h1 : euclidLp (E.restart w ν) p (fun v => chord (v.v i.succ) e) ≤
      bondLp true i.succ hs (E.restart w ν) p :=
    le_ciSup (f := fun e : Bond (s.sideAt true i.succ) =>
      euclidLp (E.restart w ν) p (fun v => chord (v.v i.succ) e))
      (Set.finite_range _).bddAbove e
  have h2 := mul_le_mul_of_nonneg_left (hstart.2 p hp)
    (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (w.val-i.succ.val))
  have h3 := mul_le_mul_of_nonneg_left hN hCp
  nlinarith only [h1, hB, h2, h3]

private theorem ratio_error {μ : Measure (Run s true)} [IsProbabilityMeasure μ]
    {p : ℝ≥0} (i : Fin s.J) (j : Fin (s.J+1)) (y : s.LevelSite true j)
    {z : ℝ} {M : ℝ} (hz : |1-z| ≤ M) :
    let f := fun v : Run s true =>
      (1-z) • average s hs true i.succ j (fun x => (v.v i.succ x : Amb s.n)) y
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ M := by
  intro f
  have hm : Measurable f :=
    ((CalScalarLong.measurable_average_spin (hs := hs) i.succ j y).comp
      (CalScalarLong.measurable_level i.succ)).const_smul (1-z)
  have h : ∀ v, ‖f v‖ ≤ M := by
    intro q
    change ‖(1-z) • average s hs true i.succ j (fun x => (q.v i.succ x : Amb s.n)) y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (CalScalarLong.norm_average_spin _ _ _ _)).trans hz
  exact ⟨MemLp.of_bound hm.aestronglyMeasurable M (ae_of_all _ h),
    CalScalarLong.euclidLp_le_of_bound p hm.aestronglyMeasurable ((abs_nonneg _).trans hz) h⟩

private theorem noise_sq {b : ℝ} (hb : 0 ≤ b) : spinNoise b ^ 2 = b⁻¹ := by
  unfold spinNoise
  rw [inv_pow, Real.sq_sqrt hb]

private theorem conditional_mean_average {μ : Measure (Run s true)} {p : ℝ≥0} (hp : 1 ≤ p)
    (i : Fin s.J) {j : Fin (s.J+1)} (hij : i.succ ≤ j) (y : s.LevelSite true j) {Cm : ℝ}
    (h : let g := s.grid hs true i
      fieldLpLe μ p (fun v (x : g.X) =>
        (∫ q, (q x : Amb s.n) ∂E.reverse.steps i (v.v i.succ)) -
          g.predict r.φ (D.incoming true i).K (v.v i.succ) x) Cm)
    (hE : E.Valid r) :
    let g := s.grid hs true i
    let f := fun v : Run s true =>
      (∫ q, average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
        ∂E.reverse.steps i (v.v i.succ)) -
      average s hs true i.castSucc j (fun x =>
        g.predict r.φ (D.incoming true i).K (v.v i.succ) x) y
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ Cm := by
  intro g f
  have he : f = fun v => average s hs true i.castSucc j (fun x =>
        (∫ q, (q x : Amb s.n) ∂E.reverse.steps i (v.v i.succ)) -
          g.predict r.φ (D.incoming true i).K (v.v i.succ) x) y := by
    funext v
    have hK : IsMarkovKernel (E.reverse.steps i) := hE.2.2.2.1.2.2.2.1 i
    have : IsProbabilityMeasure (E.reverse.steps i (v.v i.succ)) := hK.isProbabilityMeasure _
    have hi (x : s.LevelSite true i.castSucc) : Integrable (fun q => (q x : Amb s.n))
        (E.reverse.steps i (v.v i.succ)) :=
      Integrable.of_bound (CalScalarLong.measurable_spin _ x).aestronglyMeasurable 1
        (ae_of_all _ fun _ => by simp)
    change (∫ q, average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
      ∂E.reverse.steps i (v.v i.succ)) - _ = _
    rw [CalScalarLong.integral_average _ _ _ _ hi]
    have hsplit := CalScalarLong.average_sub_smul (hs := hs) i.castSucc j
      (fun x => ∫ q, (q x : Amb s.n) ∂E.reverse.steps i (v.v i.succ))
      (fun x => g.predict r.φ (D.incoming true i).K (v.v i.succ) x) 1 y
    simpa only [one_smul] using hsplit.symm
  rw [he]
  exact average_lp_le (hs := hs) hp ((Fin.castSucc_le_succ i).trans hij) y _ Cm h

private theorem assemble (inverse : ConditionalInverse.Stmt) (bonds : CalBonds.Stmt)
    (mean : CalMeanStep.Stmt) : CalScalarShort.Stmt := by
  unfold CalScalarShort.Stmt CalMeanStep.Stmt CalBonds.Stmt at *
  refine Cal.forLargeRules_mono ?_
    (Cal.forLargeRules_and (residual_poincare inverse) (Cal.forLargeRules_and bonds mean))
  intro r hr
  rintro ⟨⟨Cr, Hr, hCr, hHr, hreg⟩, ⟨Hb, hHb, hbond⟩, ⟨Hm, hHm, hmean⟩⟩
  obtain ⟨Hf, hHf, hfluct⟩ := exists_fluctuation hr hCr hHr hreg
  have ha : 0 < r.aPred := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB : 0 < r.B := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨M, hM, hmom⟩ := exists_torus_exp_second ha
  refine ⟨max Hb (max Hm Hf), hHb.trans (le_max_left _ _), fun b₀ Cz _ hCz Cp hCp p hp => ?_⟩
  obtain ⟨Cf, hCf, hfluct⟩ := hfluct p hp
  obtain ⟨Cm, hCm, hmean⟩ := hmean Cp hCp p hp
  obtain ⟨Cb, hCb, hbound⟩ := hbond p hp
  have hCp' := hCp p hp
  refine ⟨Cf+Cm+Cz+r.B*M*(Cb+Cp p), by positivity, ?_⟩
  intro s hs D hH E hE z hz w ν hstart i j hij hjw g y
  have hiw := hij.trans hjw
  have hHb' := (le_max_left Hb (max Hm Hf)).trans hH
  have hHm' := ((le_max_left Hm Hf).trans (le_max_right Hb (max Hm Hf))).trans hH
  have hHf' := ((le_max_right Hm Hf).trans (le_max_right Hb (max Hm Hf))).trans hH
  let μ := E.restart w ν
  have := hstart.1.1
  have := CalScalarLong.isMarkov_givenV hE w
  have : IsProbabilityMeasure μ := by dsimp [μ, Reference.restart]; infer_instance
  let φ := r.φ
  let grid := s.grid hs true i
  let b := D.b i.succ.val
  let l : ℝ := (s.L : ℝ)^(j.val-i.succ.val)
  let F := fun q : Level s true i.castSucc =>
    average s hs true i.castSucc j (fun x => (q x : Amb s.n)) y
  let G := fun v : Run s true =>
    average s hs true i.succ j (fun x => (v.v i.succ x : Amb s.n)) y
  let P := fun v : Run s true =>
    average s hs true i.castSucc j (fun x => grid.predict φ (D.incoming true i).K (v.v i.succ) x) y
  let I := fun v : Run s true => ∫ q, F q ∂E.reverse.steps i (v.v i.succ)
  let a := fun v : Run s true => F (v.v i.castSucc)-I v
  let c := fun v : Run s true => I v-P v
  let d := fun v : Run s true => P v-G v
  let e := fun v : Run s true => (1-z i) • G v
  have hb : 0 < b := hE.1.2.2.2.2.2.2.2.2.2.1.1.2.2.1 (i.val+1) i.isLt
  have hℓ : 0 < l := pow_pos (by exact_mod_cast (show 0 < s.L by have := hs.2.1; omega)) _
  have hg : 0 ≤ g := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have haBd : MemLp a (p : ℝ≥0∞) μ ∧ euclidLp μ p a ≤ Cf*(g/l+g^2) :=
    hfluct s hs D hHf' E hE w ν hstart.1 i j hij hjw y
  have hcBd : MemLp c (p : ℝ≥0∞) μ ∧ euclidLp μ p c ≤ Cm*g^2 :=
    conditional_mean_average (E := E) (r := r) hp i hij y
      (hmean s hs D hHm' E hE w ν hstart i hiw) hE
  have hdBd : MemLp d (p : ℝ≥0∞) μ ∧ euclidLp μ p d ≤ r.B*M*((Cb+Cp p)*g)/l := by
    let := s.levelNeZero hs true i.succ
    let v := fun (u : Run s true) x => (u.v i.succ x : Amb s.n)
    have hvm (x : s.LevelSite true i.succ) : MemLp (fun u => v u x) (p : ℝ≥0∞) μ :=
      MemLp.of_bound ((CalScalarLong.measurable_spin i.succ x).comp
        (CalScalarLong.measurable_level i.succ)).aestronglyMeasurable 1
        (ae_of_all _ fun _ => by simp [v])
    have hbnd := (hbound s hs D hHb' E hE w ν hstart.1).1 i.succ hiw
    have hbondlp (x : s.LevelSite true i.succ) m : euclidLp μ p
          (fun u => v u (x+step (s.sideAt true i.succ) (s.sideAt true i.succ) m)-v u x) ≤
        (Cb+Cp p)*g := by
      have hh := smaller_level_bond hp hstart (hCp p hp).le hE i hiw hbnd (x,m)
      unfold euclidLp at hh ⊢
      let x' := x+step (s.sideAt true i.succ) (s.sideAt true i.succ) m
      have hmem : MemLp (fun u => v u x'-v u x) (p : ℝ≥0∞) μ := (hvm x').sub (hvm x)
      rw [← eLpNorm_norm _ hmem.aestronglyMeasurable]
      simpa only [v, x', μ, g, Fin.val_succ, chord, Bond.tip, norm_sub_rev] using hh
    exact prediction_error_le hr hE.1 hp hmom i hij y v hvm (by positivity) hbondlp
  have heBd : MemLp e (p : ℝ≥0∞) μ ∧ euclidLp μ p e ≤ Cz*g^2 := by
    have h := ((hz i).2.1).trans (min_le_right _ _)
    have hb' : Cz / b = Cz*g^2 := by rw [show g^2 = b⁻¹ from noise_sq hb.le, div_eq_mul_inv]
    exact ratio_error (p := p) i j y (h.trans_eq hb')
  have heq : (fun v => meanDefect hs z i j v y) = fun v => ((a v+c v)+d v)+e v := by
    funext v
    change F (v.v i.castSucc) - z i • G v = _
    dsimp [a,c,d,e]
    rw [sub_smul, one_smul]
    abel
  rw [heq]
  refine ⟨((haBd.1.add hcBd.1).add hdBd.1).add heBd.1, ?_⟩
  have h1 := CalScalarLong.euclidLp_add_le hp haBd.1 hcBd.1
  have h2 := CalScalarLong.euclidLp_add_le hp (haBd.1.add hcBd.1) hdBd.1
  have h3 := CalScalarLong.euclidLp_add_le hp ((haBd.1.add hcBd.1).add hdBd.1) heBd.1
  have hMo : 0 ≤ (r.B*M*(Cb+Cp p)) * g^2 := by positivity
  have hPos : 0 ≤ (Cm+Cz)*(g/l) := by positivity
  have hv : r.B*M*((Cb+Cp p)*g)/l = (r.B*M*(Cb+Cp p))*(g/l) := by ring
  change euclidLp μ p ((a+c)+d+e) ≤ _
  linarith only [h1, h2, h3, haBd.2, hcBd.2, hdBd.2, heBd.2, hMo, hPos, hv]

end

end SigmaModel.CalScalarShort

namespace SigmaModel

/-- The short arithmetic error of the homogeneous reference, P2:L5023–5039. -/
theorem CalScalarShort.proof : CalScalarShort.Stmt := by
  have inverse := ConditionalInverse.proof
  have bonds := CalBonds.proof
  exact CalScalarShort.assemble inverse bonds (CalMeanStep.proof_of bonds)

end SigmaModel
