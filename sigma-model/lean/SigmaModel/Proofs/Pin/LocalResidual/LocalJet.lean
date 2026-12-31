module

public import SigmaModel.Proofs.Pin.LocalResidual.Completion
public import SigmaModel.Proofs.Pin.LocalResidual.Cutoff
public import SigmaModel.Proofs.Pin.LocalResidual.Push
public import SigmaModel.Proofs.Lift.Uncut.WordGerm

/-! Transporting the physical tensor jet through the common completion and cutoff,
L4523 and L4563. The output is fixed during input differentiation. -/

public section

open scoped Matrix Topology RealInnerProductSpace
namespace SigmaModel.PinLocalResidual

open Bg LiftFlatScore LiftOneProof LiftUncutSmoothProof LiftOneSmoothProof Filter

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

local notation "s" => Real.log D.strength

open Classical in
@[expose] def foldedSource (x : X.Grp i) (F : PinSource (AuxCoarse D) n → ℝ)
    (S : PinSource (X.Grp (i+1)) n) : ℝ :=
  let out := fun (j : LiftLabel (AuxCoarse D) n) => (pull D X i x j.1,j.2)
  match S with
  | .inl a => ∑ j, if out j = a then F (.inl j) else 0
  | .inr (a,b) => ∑ j, ∑ k, if out j = a ∧ out k = b then F (.inr (j,k)) else 0

theorem localTensor_formula (order : ℕ) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (S : PinSource (X.Grp (i+1)) n)
    (x y : LiftLabel (X.Grp i) n) :
    D.pinLocalTensor order X i q V S x y =
      if s^13 < (X.per i).dist x.1 y.1 then 0 else
        D.pinCutoff X i x.1 y.1 (s^20) s (2*s) q V *
          foldedSource D X i x.1
            (fun S' => D.pinUncutTensor order (pairInput (D := D) x.1 y.1 q V)
              (pairOutput (D := D) x.1 y.1 V) S'
              (auxAnchor D X i x.1,x.2) (pairSecond (D := D) x.1 y.1,y.2)) S := by
  classical
  unfold LiftStepData.pinLocalTensor
  simp only [Matrix.of_apply]
  by_cases hd : s^13 < (X.per i).dist x.1 y.1
  · simp only [hd, true_or, ite_true]
  · by_cases hcut : D.pinCutoff X i x.1 y.1 (s^20) s (2*s) q V = 0
    · simp only [hd,hcut,false_or,ite_true,ite_false,zero_mul]
    · simp only [hd,hcut,false_or,ite_false]
      rfl

open Classical in
@[expose] def inputCopy (x y : X.Grp i) : (X.Grp i → Amb n) →L[ℝ] (AuxFine D → Amb n) :=
  ContinuousLinearMap.pi fun j =>
    if (X.per i).blockOf D.grid (X.per (i+1)) (pullFine D X i x j) ∈ pairBlocks (D := D) x y
      then ContinuousLinearMap.proj (pullFine D X i x j) else 0

open Classical in
@[expose] def inputConstant (x y : X.Grp i) (V : Config (X.Grp (i+1)) n) : AuxFine D → Amb n :=
  fun j => if (X.per i).blockOf D.grid (X.per (i+1)) (pullFine D X i x j) ∈
      pairBlocks (D := D) x y then 0 else pairOutput (D := D) x y V (D.chart.parent j)

theorem inputCopy_trace (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) :
    inputConstant D X i x y V + inputCopy D X i x y (ambientConfig q) =
      ambientConfig (pairInput (D := D) x y q V) := by
  classical
  funext j
  simp only [inputCopy,inputConstant,ContinuousLinearMap.pi_apply,Pi.add_apply]
  split_ifs with h <;> simp [ambientConfig,pairInput,h]

theorem inputCopy_norm (x y : X.Grp i) : ‖inputCopy D X i x y‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  simp only [inputCopy,ContinuousLinearMap.pi_apply]
  split_ifs
  · simpa only [ContinuousLinearMap.proj_apply,one_mul] using norm_le_pi_norm u _
  · simp

@[expose] def jointCopy : (X.Grp i → Amb n) →L[ℝ] (Sites X i → Amb n) :=
  ContinuousLinearMap.pi fun j => match j with
    | .inl a => ContinuousLinearMap.proj a
    | .inr _ => 0

theorem jointCopy_norm : ‖jointCopy (n := n) X i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  cases j with
  | inl a => simpa [jointCopy] using norm_le_pi_norm u a
  | inr a => simp [jointCopy]

theorem jointCopy_trace (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) :
    Sum.elim (0 : X.Grp i → Amb n) (ambientConfig V) + jointCopy X i (ambientConfig q) =
      ambientConfig (Sum.elim q V) := by
  funext j
  cases j <;> simp [jointCopy, ambientConfig]

omit [NeZero L] in
/-- A fixed output can be inserted into a joint cutoff without increasing its jet. -/
theorem inputCutoff_jet (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i+1)) n) (M : ℝ)
    (h : LiftFlatScore.JetAt 1 (pairCutoff D X i x y) (ambientConfig (Sum.elim q V)) M) :
    LiftFlatScore.JetAt 1
      (fun u => pairCutoff D X i x y
        (Sum.elim (0 : X.Grp i → Amb n) (ambientConfig V) + jointCopy X i u))
      (ambientConfig q) M := by
  rw [← jointCopy_trace X i q V] at h
  have hh := h.affine (jointCopy X i) (Sum.elim (0 : X.Grp i → Amb n) (ambientConfig V))
  simpa only [max_eq_left (jointCopy_norm (n := n) X i), one_pow, mul_one] using hh

theorem foldedSource_jet (x : X.Grp i) (u : X.Grp i → Amb n) (M : ℝ) (hM : 0 ≤ M)
    (F : PinSource (AuxCoarse D) n → (X.Grp i → Amb n) → ℝ)
    (h : ∀ S, LiftFlatScore.JetAt 1 (F S) u M)
    (S : PinSource (X.Grp (i+1)) n) :
    LiftFlatScore.JetAt 1 (fun v => foldedSource D X i x (fun S' => F S' v) S)
      u ((Fintype.card (LiftLabel (AuxCoarse D) n)+1:ℝ)^2*M) := by
  classical
  let N := (Fintype.card (LiftLabel (AuxCoarse D) n):ℝ)
  have hN : 0 ≤ N := by positivity
  rcases S with a | ⟨a,b⟩
  · unfold foldedSource
    have hs := LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
      show LiftFlatScore.JetAt 1 (fun v => if (pull D X i x j.1,j.2) = a then F (.inl j) v
        else 0) u M from by
        split
        · exact h _
        · exact (LiftFlatScore.JetAt.const 1 (0:ℝ) u).mono (by simpa using hM)
    refine hs.mono ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by change N ≤ (N+1)^2; nlinarith) hM
  · unfold foldedSource
    have hs := LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
      LiftFlatScore.JetAt.sum Finset.univ fun k _ =>
        show LiftFlatScore.JetAt 1 (fun v =>
          if (pull D X i x j.1,j.2) = a ∧ (pull D X i x k.1,k.2) = b then F (.inr (j,k)) v
          else 0) u M from by
          split
          · exact h _
          · exact (LiftFlatScore.JetAt.const 1 (0:ℝ) u).mono (by simpa using hM)
    refine hs.mono ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change N*(N*M) ≤ (N+1)^2*M
    rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN (by linarith) 2) hM

theorem completion_tensor_jet (hr : ChartReady D) (order : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n) (x y : LiftLabel (X.Grp i) n)
    (K B : ℝ) (E : ℕ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hpush : ∀ (W : Config (AuxCoarse D) n) (S : PinSource (AuxCoarse D) n)
      (Q : Config (AuxFine D) n),
      (∀ j k z, LiftFlatScore.JetAt 1 (fun w => D.pinChartInverse order W S w j k) z
        (K * D.strength ^ E)) →
      ∀ a b, 1/2 ≤ inner ℝ (W (D.chart.parent a.1) : Amb n) (Q a.1 : Amb n) →
      1/2 ≤ inner ℝ (W (D.chart.parent b.1) : Amb n) (Q b.1 : Amb n) →
      LiftFlatScore.JetAt 1 (inputTensor D order W S a b) (ambientConfig Q)
        (B*K*D.strength^(E+1)))
    (hinv : ∀ S j k z, LiftFlatScore.JetAt 1
      (fun w => D.pinChartInverse order (pairOutput (D := D) x.1 y.1 V) S w j k) z
      (K * D.strength ^ E))
    (hh : ∀ j, 1/2 ≤ inner ℝ
      (pairOutput (D := D) x.1 y.1 V (D.chart.parent j) : Amb n)
      (pairInput (D := D) x.1 y.1 q V j : Amb n)) :
    ∀ S, ∃ F : (X.Grp i → Amb n) → ℝ,
      LiftFlatScore.JetAt 1 F (ambientConfig q)
        ((Fintype.card (LiftLabel (AuxCoarse D) n)+1:ℝ)^2*(B*K*D.strength^(E+1))) ∧
      ∀ᶠ r in 𝓝 q, F (ambientConfig r) =
        foldedSource D X i x.1 (fun S' =>
          D.pinUncutTensor order (pairInput (D := D) x.1 y.1 r V)
            (pairOutput (D := D) x.1 y.1 V) S'
            (auxAnchor D X i x.1,x.2) (pairSecond (D := D) x.1 y.1,y.2)) S := by
  let W := pairOutput (D := D) x.1 y.1 V
  let Q := pairInput (D := D) x.1 y.1 q V
  let a := (auxAnchor D X i x.1,x.2)
  let b := (pairSecond (D := D) x.1 y.1,y.2)
  let F := fun S u => inputTensor D order W S a b
    (inputConstant D X i x.1 y.1 V + inputCopy D X i x.1 y.1 u)
  have hj (S : PinSource (AuxCoarse D) n) :
      LiftFlatScore.JetAt 1 (F S) (ambientConfig q) (B*K*D.strength^(E+1)) := by
    have hh' := hpush W S Q (hinv S) a b (hh a.1) (hh b.1)
    rw [← inputCopy_trace D X i x.1 y.1 q V] at hh'
    have h := hh'.affine (inputCopy D X i x.1 y.1) (inputConstant D X i x.1 y.1 V)
    simpa only [F,max_eq_left (inputCopy_norm D X i x.1 y.1),one_pow,mul_one] using h
  intro S
  refine ⟨fun u => foldedSource D X i x.1 (fun S' => F S' u) S,
    foldedSource_jet D X i x.1 _ _ (by positivity [hr.positive]) F hj S,?_⟩
  have hcont (j : AuxFine D) : Continuous (fun r : Config (X.Grp i) n =>
      (pairInput (D := D) x.1 y.1 r V j : Amb n)) := by
    classical
    unfold pairInput
    split
    · exact continuous_subtype_val.comp (continuous_apply _)
    · exact continuous_const
  have hpos (j : AuxFine D) : ∀ᶠ r in 𝓝 q, 0 < inner ℝ
      (W (D.chart.parent j) : Amb n) (pairInput (D := D) x.1 y.1 r V j : Amb n) :=
    (continuous_const.inner (hcont j)).continuousAt.eventually
      (lt_mem_nhds ((by norm_num : (0:ℝ) < 1/2).trans_le (hh j)))
  filter_upwards [hpos a.1,hpos b.1] with r ha hb
  congr 1
  funext S'
  dsimp only [F]
  rw [inputCopy_trace D X i x.1 y.1 r V]
  exact inputTensor_trace D hr order W S' a b _ ha hb

theorem localTensor_germ (H : LiftEdge.Patch D X i) (hr : ChartReady D) (hL : (L:ℝ) ≤ s)
    (order : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x y : LiftLabel (X.Grp i) n) (S : PinSource (X.Grp (i+1)) n)
    (M K B : ℝ) (E : ℕ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcut : LiftFlatScore.JetAt 1 (pairCutoff D X i x.1 y.1) (ambientConfig (Sum.elim q V)) M)
    (hpush : ∀ (W : Config (AuxCoarse D) n) (S' : PinSource (AuxCoarse D) n)
      (Q : Config (AuxFine D) n),
      (∀ j k z, LiftFlatScore.JetAt 1 (fun w => D.pinChartInverse order W S' w j k) z
        (K*D.strength^E)) →
      ∀ a b, 1/2 ≤ inner ℝ (W (D.chart.parent a.1) : Amb n) (Q a.1 : Amb n) →
      1/2 ≤ inner ℝ (W (D.chart.parent b.1) : Amb n) (Q b.1 : Amb n) →
      LiftFlatScore.JetAt 1 (inputTensor D order W S' a b) (ambientConfig Q)
        (B*K*D.strength^(E+1)))
    (hinv : ∀ e W, D.chart.IsCoherent e W → ∀ S' j k z, LiftFlatScore.JetAt 1
      (fun w => D.pinChartInverse order W S' w j k) z (K*D.strength^E)) :
    ∃ F : (X.Grp i → Amb n) → ℝ,
      LiftFlatScore.JetAt 1 F (ambientConfig q)
        (2*M*((Fintype.card (LiftLabel (AuxCoarse D) n)+1:ℝ)^2*(B*K*D.strength^(E+1)))) ∧
      ∀ᶠ r in 𝓝 q, F (ambientConfig r) = D.pinLocalTensor order X i r V S x y := by
  have hbudget : 0 ≤ 2*M*((Fintype.card (LiftLabel (AuxCoarse D) n)+1:ℝ)^2*
      (B*K*D.strength^(E+1))) := by positivity [hr.positive]
  classical
  by_cases hd : s^13 < (X.per i).dist x.1 y.1
  · refine ⟨fun _ => 0, (LiftFlatScore.JetAt.const 1 (0:ℝ) _).mono (by simpa using hbudget),
      Eventually.of_forall fun r => ?_⟩
    rw [localTensor_formula, ite_eq_left hd]
  by_cases hgood : ClosedPatch (D := D) x.1 y.1 q V
  · obtain ⟨hc,hp⟩ := pair_coherent H hL x.1 y.1 (le_of_not_gt hd) q V hgood
    obtain ⟨F,hF,htrace⟩ := completion_tensor_jet D X i hr order q V x y K B E hK hB
      hpush (hinv _ _ hc) hp S
    let χ := fun u => pairCutoff D X i x.1 y.1
      (Sum.elim (0 : X.Grp i → Amb n) (ambientConfig V) + jointCopy X i u)
    have hχ := inputCutoff_jet D X i x.1 y.1 q V M hcut
    refine ⟨fun u => χ u * F u, ?_, ?_⟩
    · simpa only [pow_one,χ] using hχ.mul hF
    · filter_upwards [htrace] with r hr'
      rw [localTensor_formula, ite_eq_right hd, hr']
      unfold χ
      rw [jointCopy_trace, pairCutoff_trace D X i hr.positive.le
        (by linarith [H.next, H.strength_pos])]
      rfl
  · refine ⟨fun _ => 0, (LiftFlatScore.JetAt.const 1 (0:ℝ) _).mono (by simpa using hbudget),?_⟩
    filter_upwards [cutoff_off_eventually D X i (zero_lt_one.trans_le hr.hs) x.1 y.1 q V hgood]
      with r hr'
    rw [localTensor_formula, ite_eq_right hd, hr',zero_mul]

end
end SigmaModel.PinLocalResidual

