module

public import SigmaModel.Proofs.Pin.GoodPatch.Source

/-! Transfer of the first-index tensor divergence to the common completion, L4551–L4557. -/

public section

open Filter
open scoped Matrix Topology
namespace SigmaModel.PinGoodPatch.GoodPatch

open LiftGluingProof Tools ObsTorus LocScore

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (P : GoodPatch D X i)

theorem tensor_real_outside (order : ℕ) (S : PinSource (X.Grp (i + 1)) n)
    (x : LiftLabel (X.Grp i) n) (τ : Bg.RotPlane n)
    (hx : P.H.s ^ 13 < P.H.T.dist P.x x.1)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    D.pinLocalTensor order X i q V S x (P.x, τ) = 0 := by
  classical
  unfold LiftStepData.pinLocalTensor
  dsimp only [Matrix.of_apply]
  rw [ite_eq_left (Or.inl (by rw [dist_symm]; exact hx))]

theorem tensor_aux_outside (order : ℕ) (hLocal : TensorLocal (D := D) order)
    (S : PinSource (AuxCoarse D) n) (x : LiftLabel (AuxFine D) n) (τ : Bg.RotPlane n)
    (hx : P.H.s ^ 13 < P.H.A.dist (P.H.A.proj P.v₀) x.1)
    (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n) (e : Sph n)
    (hc : LiftCoherentPair D e q V) :
    D.pinUncutTensor order q V S x (P.H.A.proj P.v₀, τ) = 0 := by
  apply (hLocal S x (P.H.A.proj P.v₀, τ)).1 _ e q V hc
  rw [dist_symm] at hx
  cases S with
  | inl a => exact hx.trans_le (le_max_left _ _)
  | inr ab => exact hx.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem inner_action_match {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    {v : Lattice} (hv : euclNorm v ≤ 4 * P.H.s ^ 18)
    (hn : P.H.T.dist P.x (P.realSite v) ≤ P.H.s ^ 13)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (ζ : Bg.RotPlane n) :
    liftBasisDeriv (P.realSite v, ζ) (fun u => jointAction D X i u V) q =
      liftBasisDeriv (P.H.A.proj v, ζ) (fun u =>
        D.chart.action u + D.chart.cost u (P.W V)) (P.Q q V) := by
  have hp : P.H.T.proj (v-P.v₀) = P.realSite v - P.x := by
    rw [← root_site P.H P.x]
    simp only [realSite, PatchContext.sourceSite, map_sub, map_add]
    abel
  have hn' := euclNorm_add_le v (-P.v₀)
  rw [← sub_eq_add_neg, euclNorm_neg] at hn'
  have hshort : 2 * euclNorm (v-P.v₀) < P.H.s ^ 30 := by
    have h : 2 * euclNorm (v-P.v₀) ≤ 16 * P.H.s ^ 18 := by linarith [P.offset_small]
    exact h.trans_lt ((mul_lt_mul_of_pos_right (by linarith [P.wide] : (16 : ℝ) < P.H.s)
      (pow_pos (by linarith [P.H.log]) _)).trans_le
      (by rw [← pow_succ']; exact P.H.pow_mono 19 30 (by decide)))
  rw [dist_eq_of_short P.H.T P.H.long (v-P.v₀) hp hshort] at hn
  have hv₂ := euclNorm_add_le (v-P.v₀) P.v₀
  rw [sub_add_cancel] at hv₂
  have h := LiftFlat.centreDist_add_le D.grid 0 v 0
  rw [zero_add] at h
  have h₀ := (IndexSpread.proof D.grid P.H.lawful 0 0).2.1
  rw [P.H.lawful.origin, P.H.side] at h₀
  have hL := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 13 (by decide))
  have hv' : D.grid.centreDist v 0 ≤ P.H.s ^ 18 :=
    (show D.grid.centreDist v 0 ≤ 4 * P.H.s ^ 13 by
      linarith [offset_norm P.H P.x]).trans
      ((P.H.pow_mul_le 4 (by linarith [P.H.log]) 13).trans (P.H.pow_mono 14 18 (by decide)))
  have h := P.H.joint_input_match P.Y v hform hreg (by omega : 0 < n) hv' q V ζ
  exact h

/-- The reference divergence of the tensor equals its uncut divergence at the root. -/
theorem divergence_glue {A : ℕ → ℝ} {F : FormClass}
    (hreg : D.grid.IsRegular A) (hform : IsForm F D.form)
    (order : ℕ) (hLocal : TensorLocal (D := D) order)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (S : PinSource Lattice n) (hS : P.SourceSmall S) (τ : Bg.RotPlane n) :
    pinDiv (fun u => jointAction D X i u V)
      (fun u => D.pinLocalTensor order X i u V (P.realSource S)) q (P.x, τ) =
    pinDiv (fun u => D.chart.action u + D.chart.cost u (P.W V))
      (fun u => D.pinUncutTensor order u (P.W V) (P.auxSource S)) (P.Q q V)
        (P.H.A.proj P.v₀, τ) := by
  classical
  let C := fun u => D.pinLocalTensor order X i u V (P.realSource S)
  let E := fun u => D.pinUncutTensor order u (P.W V) (P.auxSource S)
  let U := fun u => jointAction D X i u V
  let U' := fun u => D.chart.action u + D.chart.cost u (P.W V)
  let x := (P.x, τ)
  let x' := (P.H.A.proj P.v₀, τ)
  change pinDiv U C q x = pinDiv U' E (P.Q q V) x'
  rw [pinDiv_site, pinDiv_site]
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  congr 1
  · unfold liftDiv
    have hsum := P.sum_real
      (fun b => C q b x * liftBasisDeriv b U q - liftBasisDeriv b (fun u => C u b x) q)
      (fun b hb => by
        have hfar := (P.H.pow_mono 13 18 (by decide)).trans_lt hb
        have he (u : Config (X.Grp i) n) : C u b x = 0 :=
          P.tensor_real_outside order (P.realSource S) b τ hfar u V
        rw [he q, deriv_zero_of_const b q (fun u => C u b x) 0
          (Filter.Eventually.of_forall fun _ => he _)]
        ring)
    have hsum' := P.sum_aux (fun b => E (P.Q q V) b x' * liftBasisDeriv b U' (P.Q q V) -
      liftBasisDeriv b (fun u => E u b x') (P.Q q V)) (fun b hb => by
        have hfar := (P.H.pow_mono 13 18 (by decide)).trans_lt hb
        have he : E (P.Q q V) b x' = 0 :=
          P.tensor_aux_outside order hLocal (P.auxSource S) b τ hfar _ _ _
            (P.common_coherent q V (P.weak_good q V hg))
        have hd : liftBasisDeriv b (fun u => E u b x') (P.Q q V) = 0 := by
          apply deriv_zero_of_const b _ _ 0
          filter_upwards [P.coherent_input_curve q V hg b] with t ht
          exact P.tensor_aux_outside order hLocal (P.auxSource S) b τ hfar _ _ _ ht
        rw [he, hd]
        ring)
    rw [hsum, hsum']
    apply Finset.sum_congr rfl
    intro a ha
    have hv := (P.mem_fineLabels a).1 ha
    have hval := P.tensor_value order hLocal hv P.offset_small q V hg S hS a.2 τ
    have hd := P.tensor_deriv order hLocal hv P.offset_small q V hg S hS a.2 τ
    rw [hx] at hval hd
    change C q (P.realSite a.1, a.2) x * _ - _ =
      E (P.Q q V) (P.H.A.proj a.1, a.2) x' * _ - _
    rw [show C q (P.realSite a.1, a.2) x = E (P.Q q V) (P.H.A.proj a.1, a.2) x' from hval,
      show liftBasisDeriv (P.realIn a) (fun u => C u (P.realIn a) x) q =
        liftBasisDeriv (P.auxIn a) (fun u => E u (P.auxIn a) x') (P.Q q V) from hd]
    by_cases hn : P.H.T.dist P.x (P.realSite a.1) ≤ P.H.s ^ 13
    · rw [P.inner_action_match hreg hform hv hn q V a.2]
    · have hz := P.tensor_real_outside order (P.realSource S) (P.realSite a.1, a.2)
        τ (lt_of_not_ge hn) q V
      have hz' : E (P.Q q V) (P.H.A.proj a.1, a.2) x' = 0 := hval.symm.trans hz
      rw [hz', zero_mul, zero_mul]
  · congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have h := P.tensor_value order hLocal P.offset_small P.offset_small q V hg S hS a b
    rw [hx] at h
    rw [show C q (P.x, a) (P.x, b) =
      E (P.Q q V) (P.H.A.proj P.v₀, a) (P.H.A.proj P.v₀, b) from h]

/-- The tensor for a distant source has zero divergence at the root on the good patch. -/
theorem divergence_far (order : ℕ) (hLocal : TensorLocal (D := D) order)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i (goodBlocks P.H P.x) q V)
    (S : PinSource (X.Grp (i + 1)) n)
    (hS : ¬ ∃ S' : PinSource Lattice n, P.SourceSmall S' ∧ P.realSource S' = S)
    (τ : Bg.RotPlane n) (U : Config (X.Grp i) n → ℝ) :
    pinDiv U (fun u => D.pinLocalTensor order X i u V S) q (P.x, τ) = 0 := by
  classical
  let C := fun u => D.pinLocalTensor order X i u V S
  have hx : P.realSite P.v₀ = P.x := root_site P.H P.x
  rw [pinDiv_site]
  have hdiag (a b : Bg.RotPlane n) : C q (P.x, a) (P.x, b) = 0 := by
    have h := P.tensor_far order hLocal P.offset_small P.offset_small q V
      (P.weak_good q V hg) S hS a b
    rwa [hx] at h
  change liftDiv U (fun r b => C r b (P.x, τ)) q +
    (∑ a : Bg.RotPlane n, ∑ b : Bg.RotPlane n, C q (P.x, a) (P.x, b) *
      liftPlaneCoord τ (Bg.planeGenerator a * Bg.planeGenerator b -
        Bg.planeGenerator b * Bg.planeGenerator a)) / 2 = 0
  simp only [hdiag, zero_mul, Finset.sum_const_zero, zero_div, add_zero]
  unfold liftDiv
  dsimp only
  rw [P.sum_real _ (fun b hb => by
    have he (u : Config (X.Grp i) n) : C u b (P.x, τ) = 0 :=
      P.tensor_real_outside order S b τ ((P.H.pow_mono 13 18 (by decide)).trans_lt hb) u V
    rw [he q, deriv_zero_of_const b q (fun u => C u b (P.x, τ)) 0
      (Filter.Eventually.of_forall fun _ => he _)]
    ring)]
  apply Finset.sum_eq_zero
  intro a ha
  have hv := (P.mem_fineLabels a).1 ha
  have he := P.tensor_far order hLocal hv P.offset_small q V (P.weak_good q V hg) S hS a.2 τ
  rw [hx] at he
  have hd : liftBasisDeriv (P.realIn a) (fun u => C u (P.realIn a) (P.x, τ)) q = 0 := by
    apply deriv_zero_of_const (P.realIn a) q _ 0
    filter_upwards [P.weak_input q V hg (P.realIn a)] with t ht
    have h := P.tensor_far order hLocal hv P.offset_small _ V ht S hS a.2 τ
    rwa [hx] at h
  rw [show C q (P.realIn a) (P.x, τ) = 0 from he, hd, zero_mul, sub_self]

end SigmaModel.PinGoodPatch.GoodPatch

