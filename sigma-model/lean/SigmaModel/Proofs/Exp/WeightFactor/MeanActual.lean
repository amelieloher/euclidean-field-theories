module

public import SigmaModel.Proofs.Exp.WeightFactor.MeanJets
public import SigmaModel.Proofs.Exp.WeightFactor.AffineJets
public import SigmaModel.Proofs.Exp.WeightFactor.FixedRegion

/-! # Projected mean jets on the actual common free set (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform norm bound on the projected Gaussian mean from separate entry budgets. -/
theorem tangentMean_jet_bound {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι] {n r : ℕ}
    {x : E} {T : E → ι → Sph n} {F : E → ρ → Amb n} {D : Matrix ρ ι ℝ}
    {C : Matrix ι ι ℝ} {A B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ i, LiftFlatScore.JetAt r (fun z => (T z i : Amb n)) x A)
    (hF : ∀ h, LiftFlatScore.JetAt r (fun z => F z h) x B)
    (hD : ∀ h i, ‖D h i‖ ≤ B) (hC : ∀ i j, ‖C i j‖ ≤ B) (i : ι) :
    LiftFlatScore.JetAt r (fun z => tangentMean D C (T z) (F z) i) x
      ((1+(2:ℝ)^(2*r)*A^2)^2 * Fintype.card ι * Fintype.card ρ * B^3) := by
  let J := 1+(2:ℝ)^(2*r)*A^2
  let N := (Fintype.card ρ : ℝ)*(B*B)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let f (y : ι) (z : E) := ∑ h, D h y • F z h
  have hf (y : ι) : LiftFlatScore.JetAt r (f y) x N := by
    simpa only [N,Finset.card_univ] using
      weighted_jet Finset.univ hB (fun h _ => hD h y) (fun h _ => hF h)
  let q (y : ι) (z : E) := tang (T z y : Amb n) (f y z)
  have hq (y : ι) : LiftFlatScore.JetAt r (q y) x (J*N) := tang_jet (hT y) (hf y)
  have hs := weighted_jet Finset.univ (mul_nonneg hJ hN)
    (fun y _ => hC i y) (fun y _ => hq y)
  have hm := (tang_jet (hT i) hs).smul (-1)
  convert hm using 1
  · funext z
    simp [tangentMean,q,f]
  · simp only [Real.norm_eq_abs,abs_neg,abs_one,one_mul,Finset.card_univ]
    dsimp [J,N]
    ring

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

open Classical in
theorem mu_readout (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (R : Finset (RowOf G ⊕ G')) (S : Finset G)
    (hr : X.rows s.B s.m = R) (hs : X.free s.B s.m = S)
    (y : G) (hy : y ∈ S) :
    X.mu s y = tangentMean (fun h : R => fun i : S => X.rowK h i)
      (fun i j : S => X.covK s.B s.m i j) (fun i : S => X.parent s.V i)
      (fun h : R => X.affine s h) ⟨y,hy⟩ := by
  subst R
  subst S
  simp only [StepOn.mu,hy,dite_true]
  rfl

open Classical in
/-- Mean jets for two steps with a common regional indexing set. The modulus is provided by the
finite matrix mean theorem. -/
theorem actual_mean_difference (X₀ : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (r : ℕ) (A C : ℝ) (hC : 0 ≤ C) :
    ∃ L > 0, ∀ (X Y : StepOn 𝕜 n G G') (s : StepState n G G')
      (V : E → Config G' n) (x : E) (t : ℝ), 0 ≤ t →
      RegionalAgreement X X₀ → Common X Y → s.B = B → s.m = m →
      (∀ y, LiftFlatScore.JetAt r (fun z => (X.parent (V z) y : Amb n)) x A) →
      (∀ h ∈ X.rows B m, LiftFlatScore.JetAt r (fun z => X.affine (varyingState s V z) h) x C) →
      (∀ h ∈ X.rows B m, LiftFlatScore.JetAt r (fun z => X.affine (varyingState s V z) h -
        Y.affine (varyingState s V z) h) x t) →
      (∀ h y, ‖X.rowK h y‖ ≤ C ∧ ‖Y.rowK h y‖ ≤ C ∧ ‖X.rowK h y-Y.rowK h y‖ ≤ t) →
      (∀ y y', ‖X.covK B m y y'‖ ≤ C ∧ ‖Y.covK B m y y'‖ ≤ C ∧
        ‖X.covK B m y y'-Y.covK B m y y'‖ ≤ t) →
      ∀ y, LiftFlatScore.JetAt r
        (fun z => X.mu (varyingState s V z) y - Y.mu (varyingState s V z) y)
        x (L*t) := by
  obtain ⟨L,hL,hm⟩ := tangentMean_difference (P := E) (n := n)
    (ι := X₀.free B m) (ρ := X₀.rows B m) r A C hC
  refine ⟨L,hL,?_⟩
  intro X Y s V x t ht hreg hcommon hB hm' hT hF hFd hD hCov y
  have hfree := hreg.free B m
  have hrows := hreg.rows B m
  let T : E → X₀.free B m → Sph n := fun z i => X.parent (V z) i
  let F : E → X₀.rows B m → Amb n := fun z h => X.affine (varyingState s V z) h
  let F' : E → X₀.rows B m → Amb n := fun z h => Y.affine (varyingState s V z) h
  let D : Matrix (X₀.rows B m) (X₀.free B m) ℝ := fun h i => X.rowK h i
  let D' : Matrix (X₀.rows B m) (X₀.free B m) ℝ := fun h i => Y.rowK h i
  let W : Matrix (X₀.free B m) (X₀.free B m) ℝ := fun i j => X.covK B m i j
  let W' : Matrix (X₀.free B m) (X₀.free B m) ℝ := fun i j => Y.covK B m i j
  have hF₀ (h : X₀.rows B m) := hF h (hrows.symm ▸ h.property)
  have hFd₀ (h : X₀.rows B m) := hFd h (hrows.symm ▸ h.property)
  by_cases hy : y ∈ X₀.free B m
  · have H := hm x T F F' D D' W W' t ht (fun i => hT i) hF₀ hFd₀
      (fun h i => hD h i) (fun i j => hCov i j) ⟨y,hy⟩
    convert H using 1
    funext z
    have hxR : X.rows (varyingState s V z).B (varyingState s V z).m = X₀.rows B m := by
      simpa only [varyingState,hB,hm'] using hrows
    have hxS : X.free (varyingState s V z).B (varyingState s V z).m = X₀.free B m := by
      simpa only [varyingState,hB,hm'] using hfree
    have hyR : Y.rows (varyingState s V z).B (varyingState s V z).m = X₀.rows B m :=
      (hcommon.rows _ _).symm.trans hxR
    have hyS : Y.free (varyingState s V z).B (varyingState s V z).m = X₀.free B m :=
      (hcommon.free _ _).symm.trans hxS
    rw [mu_readout X _ _ _ hxR hxS y hy,mu_readout Y _ _ _ hyR hyS y hy]
    simp only [varyingState,hB,hm',← hcommon.parent (V z),D,D',W,W',T,F,F']
  · have hy' : y ∉ X.free B m := by rw [hfree]; exact hy
    have hy'' : y ∉ Y.free B m := by rw [← hcommon.free]; exact hy'
    simpa only [StepOn.mu,varyingState,hB,hm',hy',hy'',dite_false,sub_self,norm_zero] using
      (LiftFlatScore.JetAt.const (E := E) r (0 : Amb n) x).mono
        (by simpa only [norm_zero] using mul_nonneg hL.le ht)

end SigmaModel.WeightFactor


