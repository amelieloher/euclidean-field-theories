module

public import SigmaModel.Proofs.Lift.ErrorApprox.Tail
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Exp.Failure.Geometry
public import SigmaModel.Defs.Lift.Completion
public import SigmaModel.Proofs.Obs.EdgeMap.Pointwise
public import SigmaModel.Proofs.Loc.Near.Scales
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Uniform size of the chord test in L4060 and its union bound. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.LiftErrorApproxProof

open Classical in
theorem blockSites_card {X : TorusChain} {g : StepGrid} {i : ℕ}
    (hg : g.IsLawful) (hc : (X.per i).IsCoarse g (X.per (i+1)))
    (S : Finset (X.Grp (i+1))) :
    (X.liftBlockSites g i S).card ≤ S.card * Fintype.card g.block := by
  let E := ObsEnergy.blockSiteEquiv hg hc
  have hsub : X.liftBlockSites g i S ⊆ (S ×ˢ (Finset.univ : Finset g.block)).image E := by
    intro x hx
    obtain ⟨⟨Y,k⟩, rfl⟩ := E.surjective x
    apply Finset.mem_image.mpr
    refine ⟨(Y,k), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    have hp : (X.per i).blockOf g (X.per (i+1)) (E (Y,k)) = Y := by
      rw [ObsEnergy.blockSiteEquiv_apply]
      exact ExpFailure.blockOf_siteOf hg hc Y k.property
    have hm := (Finset.mem_filter.mp hx).2
    rw [hp] at hm
    exact hm
  exact (Finset.card_le_card hsub).trans (by simpa using
    (Finset.card_image_le (s := S ×ˢ (Finset.univ : Finset g.block)) (f := E)))

open Classical in
theorem patch_bad_le {n J : ℕ} (X : TorusChain) (g : StepGrid) (b b' s : ℝ)
    (i : Fin J) (S : Finset (X.Grp (i.val+1))) (μ : Measure (X.LocHistory J n))
    (hs : 0 < s) (τ : ℝ≥0∞)
    (hf : ∀ e : EdgeOf (X.Grp i), μ {q | s ≤ X.liftFineChord b i (q i.castSucc) e} ≤ τ)
    (hV : ∀ e : EdgeOf (X.Grp (i.val+1)), μ {q | s ≤
      X.liftFineChord b' (i.val+1) (q i.succ) e} ≤ τ)
    (hp : ∀ x : X.Grp i, μ {q | s ≤ X.liftParentChord g b i (q i.castSucc) (q i.succ) x} ≤ τ) :
    μ {q | ¬ ∀ e, X.liftPatchChords g b b' i S (q i.castSucc) (q i.succ) e < s} ≤
      (((X.liftBlockSites g i S).card * 3 + S.card * 2 : ℕ) : ℝ≥0∞) * τ := by
  let T := X.liftBlockSites g i S
  let I : Finset (EdgeOf (X.Grp i)) := T ×ˢ (Finset.univ : Finset (Fin 2))
  let O : Finset (EdgeOf (X.Grp (i.val+1))) := S ×ˢ (Finset.univ : Finset (Fin 2))
  let A := fun e : EdgeOf (X.Grp i) => {q : X.LocHistory J n |
    s ≤ X.liftFineChord b i (q i.castSucc) e}
  let B := fun e : EdgeOf (X.Grp (i.val+1)) => {q : X.LocHistory J n |
    s ≤ X.liftFineChord b' (i.val+1) (q i.succ) e}
  let C := fun x : X.Grp i => {q : X.LocHistory J n |
    s ≤ X.liftParentChord g b i (q i.castSucc) (q i.succ) x}
  have hsub : {q : X.LocHistory J n |
      ¬ ∀ e, X.liftPatchChords g b b' i S (q i.castSucc) (q i.succ) e < s} ⊆
      (⋃ e ∈ I, A e) ∪ (⋃ e ∈ O, B e) ∪ (⋃ x ∈ T, C x) := by
    intro q hq
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hq
    obtain ⟨a,ha⟩ := hq
    rcases a with e | e | x
    · change s ≤ (if e.1 ∈ T ∧ (X.per i).tip e ∈ T then
        X.liftFineChord b i (q i.castSucc) e else 0) at ha
      split_ifs at ha with h
      · exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨e,
          Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, ha⟩))
      · linarith
    · change s ≤ (if e.1 ∈ S ∧ (X.per (i.val+1)).tip e ∈ S then
        X.liftFineChord b' (i.val+1) (q i.succ) e else 0) at ha
      split_ifs at ha with h
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e,
          Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, ha⟩))
      · linarith
    · change s ≤ (if x ∈ T then X.liftParentChord g b i (q i.castSucc) (q i.succ) x
        else 0) at ha
      split_ifs at ha with h
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x,h,ha⟩)
      · linarith
  calc
    _ ≤ μ ((⋃ e ∈ I, A e) ∪ (⋃ e ∈ O, B e) ∪ (⋃ x ∈ T, C x)) := measure_mono hsub
    _ ≤ (μ (⋃ e ∈ I, A e) + μ (⋃ e ∈ O, B e)) + μ (⋃ x ∈ T, C x) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ((I.card : ℝ≥0∞) * τ + (O.card : ℝ≥0∞) * τ) + (T.card : ℝ≥0∞) * τ := by
      have hb {ι : Type} (S : Finset ι) (F : ι → Set (X.LocHistory J n))
          (h : ∀ e, μ (F e) ≤ τ) : μ (⋃ e ∈ S, F e) ≤ (S.card : ℝ≥0∞) * τ :=
        (measure_biUnion_finset_le S F).trans (by
          simpa using Finset.sum_le_sum (s := S) (fun e _ => h e))
      exact add_le_add (add_le_add (hb I A hf) (hb O B hV)) (hb T C hp)
    _ = _ := by
      simp only [I,O, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, T]
      ring

open Classical in
theorem patch_count (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero L] (D : LiftStepData n L)
      (X : TorusChain) (i : ℕ) (Y : X.Grp (i+1)),
      D.grid.IsLawful → D.grid.side = L → (X.per i).IsCoarse D.grid (X.per (i+1)) →
      1 ≤ Real.log D.strength →
      let S := liftGluingBlocks D X i Y
      ((X.liftBlockSites D.grid i S).card * 3 + S.card * 2 : ℝ) ≤
        C * Real.log D.strength ^ 40 := by
  obtain ⟨K,hK,h⟩ := TorusSiteDist.proof
  refine ⟨4*K*(3*(L:ℝ)^2+2),by positivity,?_⟩
  intro n _ D X i Y hg hL hc hs S
  let s := Real.log D.strength
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hC : (S.card : ℝ) ≤ K * (1+s^20)^2 := by
    apply (h _ (X.per (i+1))).growth Y _ S (by positivity)
    intro x hx
    have hh := (Finset.mem_filter.mp hx).2
    have hd := Tools.dist_nonneg (X.per (i+1)) x Y
    have hd' : (X.per (i+1)).dist x Y ≤ s^20 :=
      (le_mul_of_one_le_left hd hL').trans hh
    simpa only [Tools.dist_symm (X.per (i+1)) x Y] using hd'
  have hS : (S.card : ℝ) ≤ 4*K*s^40 := by
    calc
      _ ≤ K * (1+s^20)^2 := hC
      _ ≤ K * (2*s^20)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [one_le_pow₀ hs (n := 20)]) _) hK.le
      _ = _ := by ring
  have hcard := blockSites_card hg hc S
  rw [show Fintype.card D.grid.block = L^2 by
    simpa [hL] using ObsEdgeMap.grid_card hg] at hcard
  have hcard' : ((X.liftBlockSites D.grid i S).card : ℝ) ≤ S.card * (L:ℝ)^2 := by
    exact_mod_cast hcard
  calc
    _ ≤ (S.card : ℝ) * (3*(L:ℝ)^2+2) := by linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by ring)

/-- The stretched exponential in log stiffness absorbs every fixed power,
with a constant that may depend on the moment and no new stiffness threshold. -/
theorem log_tail_power (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ b ≥ 1,
      b ^ (40:ℕ) * Real.exp (-c * Real.log b ^ (3/2:ℝ)) ≤ C * b ^ (-R) := by
  let t := ((R+40)/c)^2
  refine ⟨Real.exp ((R+40)*t),Real.exp_pos _,?_⟩
  intro b hb
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  let s := Real.log b
  have hs : 0 ≤ s := Real.log_nonneg hb
  have he : s ^ (3/2:ℝ) = s * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1+1/2 by ring]
    by_cases h : s = 0
    · rw [h, Real.zero_rpow (by norm_num : (1+1/2:ℝ) ≠ 0)]
      simp
    · rw [Real.rpow_add (lt_of_le_of_ne hs (Ne.symm h)), Real.rpow_one]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hb0,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  change s * (40:ℝ) + -c*s^(3/2:ℝ) ≤ (R+40)*t + s*(-R)
  rw [he]
  by_cases h : s ≤ t
  · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ R+40 by linarith),
      mul_nonneg (mul_nonneg hc.le hs) (Real.sqrt_nonneg s)]
  · have hsq : (R+40)/c ≤ Real.sqrt s := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hs]
      exact le_of_not_ge h
    have hm := (div_le_iff₀ hc).mp hsq
    nlinarith [mul_le_mul_of_nonneg_left hm hs,
      mul_nonneg (show 0 ≤ R+40 by linarith) (sq_nonneg ((R+40)/c))]

open Classical in
theorem patch_probability {n L J : ℕ} [NeZero L] (D : LiftStepData n L)
    (X : TorusChain) (i : Fin J) (hi : i.val+1 < J) (Y : X.Grp (i.val+1))
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (μ : Measure (X.LocHistory J n))
    (hg : D.grid = g i) (hb : D.strength = b i) (hb' : D.nextStrength = b (i.val+1))
    (hs : 2 ≤ Real.log (b i)) (hlog : Real.log (b i)/2 ≤ Real.log (b (i.val+1)))
    (hlog' : Real.log (b (i.val+1)) ≤ 2*Real.log (b i))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (htail : ∀ e : LocChord X i, μ {q | Real.log (b i)/3 < |locChord g b i e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b i)^(3/2:ℝ))))
    (htail' : ∀ e : LocChord X (i.val+1),
      μ {q | Real.log (b (i.val+1))/3 < |locChord g b ⟨i.val+1,hi⟩ e q|} ≤
      ENNReal.ofReal (C*Real.exp (-c*Real.log (b (i.val+1))^(3/2:ℝ)))) :
    let S := liftGluingBlocks D X i Y
    μ {q | ¬∀ e, X.liftPatchChords D.grid D.strength D.nextStrength i S
      (q i.castSucc) (q i.succ) e < Real.log D.strength} ≤
      (((X.liftBlockSites D.grid i S).card*3+S.card*2:ℕ):ℝ≥0∞) *
        ENNReal.ofReal (C*Real.exp (-(c/4)*Real.log (b i)^(3/2:ℝ))) := by
  intro S
  let s := Real.log (b i)
  let t := Real.log (b (i.val+1))
  let τ := ENNReal.ofReal (C*Real.exp (-(c/4)*s^(3/2:ℝ)))
  have ht : 0 ≤ t := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hpow : s^(3/2:ℝ)/4 ≤ t^(3/2:ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ s/2 by positivity) hlog (by norm_num : 0 ≤ (3/2:ℝ))
    rw [Real.div_rpow hs0 (by norm_num)] at h
    have h2 : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
      calc
        _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by norm_num
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hs0 _) (by positivity) h2).trans h
  have hτ : ENNReal.ofReal (C*Real.exp (-c*s^(3/2:ℝ))) ≤ τ := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [Real.rpow_nonneg hs0 (3/2:ℝ)]
  have hτ' : ENNReal.ofReal (C*Real.exp (-c*t^(3/2:ℝ))) ≤ τ := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
  rw [hb,hb',hg]
  apply patch_bad_le X (g i) (b i) (b (i.val+1)) s i S μ (by linarith) τ
  · intro e
    refine (measure_mono (fun q hq => ?_)).trans ((htail (.inl e)).trans hτ)
    change s ≤ locChord g b i (.inl e) q at hq
    exact (by linarith : s/3<s).trans_le (hq.trans (le_abs_self _))
  · intro e
    refine (measure_mono (fun q hq => ?_)).trans ((htail' (.inl e)).trans hτ')
    change s ≤ locChord g b (⟨i.val+1,hi⟩ : Fin J) (.inl e) q at hq
    exact (by linarith : t/3<s).trans_le (hq.trans (le_abs_self _))
  · intro x
    refine (measure_mono (fun q hq => ?_)).trans ((htail (.inr x)).trans hτ)
    change s ≤ locChord g b i (.inr x) q at hq
    exact (by linarith : s/3<s).trans_le (hq.trans (le_abs_self _))

end SigmaModel.LiftErrorApproxProof
