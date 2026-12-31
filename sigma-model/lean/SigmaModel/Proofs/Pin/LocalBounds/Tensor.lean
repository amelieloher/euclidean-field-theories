module

public import SigmaModel.Proofs.Pin.LocalBounds.Decay
public import SigmaModel.Proofs.Pin.LocalBounds.Distances
public import SigmaModel.Proofs.Pin.LocalBounds.Assembly

/-! Coefficientwise tensor bounds in PinLocalBounds, L4517–L4549.
The estimate is folded with nonnegative summable auxiliary weights. -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof Tools ObsTorus
open scoped Matrix

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

structure TensorEstimate (D : LiftStepData n L) (order : ℕ)
    (K a K' : ℝ) (r : ℕ) : Prop where
  leading : ∀ (e : Sph n) (S : PinSource (AuxCoarse D) n),
    ∃ B : Matrix (LiftLabel (AuxFine D) n) (LiftLabel (AuxFine D) n) ℝ,
      (∀ x y, |B x y| ≤ K * Real.exp (-a * D.pinDiameter S x.1 y.1)) ∧
      ∀ p ∈ D.commonBox 50, ∀ x y,
        |D.pinUncutTensor order (D.commonRead e p).1 (D.commonRead e p).2 S x y -
          spinNoise D.strength^2 * B x y| ≤
          K' * spinNoise D.strength^3 * Real.log D.strength^r
  range_zero : ∀ (S : PinSource (AuxCoarse D) n) (x y : LiftLabel (AuxFine D) n),
    Real.log D.strength^13 < D.pinDiameter S x.1 y.1 →
    ∀ e q V, LiftCoherentPair D e q V → D.pinUncutTensor order q V S x y = 0

variable {X : TorusChain} {i : ℕ} {H : Patch D X i}

namespace TensorPatch

variable (R : TensorPatch H)

theorem coherent_pair (hL : (L : ℝ) ≤ H.s) : LiftCoherentPair D R.pole R.Q R.W := by
  obtain ⟨hV, hq, hz⟩ := R.coherent hL
  refine ⟨hV, hq, hz.trans ?_⟩
  have hs : 1 ≤ H.s := by linarith [H.log]
  exact (pow_le_pow_right₀ hs (show 2 ≤ 60 by decide)).trans
    (by linarith [pow_nonneg (show 0 ≤ H.s by positivity) 60])

private theorem aux_entry (order : ℕ) (K a K' E : ℝ) (r : ℕ)
    (ha : 0 < a) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hE : 0 ≤ E)
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E * Real.exp (a*d))
    (hErr : K' * spinNoise D.strength * H.s^r * ((1+(L:ℝ))^52 * (1+H.s^13)^52) ≤ 1)
    (hL : (L : ℝ) ≤ H.s) (hn : (n+1:ℝ) ≤ H.s)
    (hsmall : spinNoise D.strength * (2*H.s^60) < 1)
    (hest : TensorEstimate D order K a K' r)
    (S : PinSource (AuxCoarse D) n) (x y : LiftLabel (AuxFine D) n)
    (d₀ d₁ d₂ : ℝ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hδ : 0 ≤ D.pinDiameter S x.1 y.1)
    (h₀ : d₀ ≤ D.pinDiameter S x.1 y.1 + L)
    (h₁ : d₁ ≤ D.pinDiameter S x.1 y.1 + L)
    (h₂ : d₂ ≤ D.pinDiameter S x.1 y.1 + L) :
    |D.pinUncutTensor order R.Q R.W S x y| ≤
      spinNoise D.strength^2 * (K*E*(1+(L:ℝ))^52+1) *
      (1+d₀)⁻¹^10 * (1+d₁)⁻¹^21 * (1+d₂)⁻¹^21 := by
  let g := spinNoise D.strength
  have hg : 0 ≤ g := inv_nonneg.mpr (Real.sqrt_nonneg _)
  obtain ⟨p, hp, hr⟩ := R.common_read hL hn hsmall
  obtain ⟨B, hB, hnear⟩ := hest.leading R.pole S
  have he := hnear p hp x y
  rw [hr] at he
  have hc : |D.pinUncutTensor order R.Q R.W S x y| ≤
      g^2 * (K*Real.exp (-a*D.pinDiameter S x.1 y.1) + K'*g*H.s^r) := by
    let c := D.pinUncutTensor order R.Q R.W S x y
    calc
      _ = |(c - g^2*B x y) + g^2*B x y| := by rw [sub_add_cancel]
      _ ≤ |c - g^2*B x y| + |g^2*B x y| := abs_add_le _ _
      _ ≤ K'*g^3*H.s^r + g^2*(K*Real.exp (-a*D.pinDiameter S x.1 y.1)) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
        exact add_le_add he (mul_le_mul_of_nonneg_left (hB x y) (sq_nonneg g))
      _ = _ := by ring
  exact weighted_coefficient a K E L H.s g K' r ha hK hE (Nat.cast_nonneg _)
    (by linarith [H.log]) hg hK' hpoly hErr _ _ d₀ d₁ d₂ hδ hd₀ hd₁ hd₂ h₀ h₁ h₂
    (fun hz => hest.range_zero S x y hz R.pole R.Q R.W (R.coherent_pair hL)) hc

theorem aux_single (order : ℕ) (K a K' E : ℝ) (r : ℕ)
    (ha : 0 < a) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hE : 0 ≤ E)
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E * Real.exp (a*d))
    (hErr : K' * spinNoise D.strength * H.s^r * ((1+(L:ℝ))^52 * (1+H.s^13)^52) ≤ 1)
    (hL : (L : ℝ) ≤ H.s) (hn : (n+1:ℝ) ≤ H.s)
    (hsmall : spinNoise D.strength * (2*H.s^60) < 1)
    (hest : TensorEstimate D order K a K' r)
    (τ η : Bg.RotPlane n) (j : LiftLabel (AuxCoarse D) n) :
    |D.pinUncutTensor order R.Q R.W (.inl j) (R.xAux,τ) (R.yAux,η)| ≤
      spinNoise D.strength^2 * (K*E*(1+(L:ℝ))^52+1) *
      radial H.T R.x R.y 10 * radial H.B 0 j.1 21 := by
  let δ := D.pinDiameter (.inl j) R.xAux R.yAux
  have hd0 : H.A.dist R.xAux R.yAux ≤ δ := le_max_left _ _
  have hd1 : (liftAux L D.strength).liftParentDist D.grid 0 R.xAux j.1 ≤ δ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hδ : 0 ≤ δ := (dist_nonneg _ _ _).trans hd0
  have h := aux_entry R order K a K' E r ha hK hK' hE hpoly hErr hL hn hsmall hest
    (.inl j) (R.xAux,τ) (R.yAux,η) (H.T.dist R.x R.y) (H.B.dist 0 j.1) 0
    (dist_nonneg _ _ _) (dist_nonneg _ _ _) le_rfl hδ
    (by rw [← R.pair_dist]; linarith [Nat.cast_nonneg (α := ℝ) L])
    (R.source_dist j.1 |>.trans (add_le_add_left hd1 _))
    (by positivity)
  simpa only [zero_add, add_zero, inv_one, one_pow, mul_one, radial] using h

theorem aux_pair (order : ℕ) (K a K' E : ℝ) (r : ℕ)
    (ha : 0 < a) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hE : 0 ≤ E)
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E * Real.exp (a*d))
    (hErr : K' * spinNoise D.strength * H.s^r * ((1+(L:ℝ))^52 * (1+H.s^13)^52) ≤ 1)
    (hL : (L : ℝ) ≤ H.s) (hn : (n+1:ℝ) ≤ H.s)
    (hsmall : spinNoise D.strength * (2*H.s^60) < 1)
    (hest : TensorEstimate D order K a K' r)
    (τ η : Bg.RotPlane n) (j k : LiftLabel (AuxCoarse D) n) :
    |D.pinUncutTensor order R.Q R.W (.inr (j,k)) (R.xAux,τ) (R.yAux,η)| ≤
      spinNoise D.strength^2 * (K*E*(1+(L:ℝ))^52+1) *
      radial H.T R.x R.y 10 * radial H.B 0 j.1 21 * radial H.B 0 k.1 21 := by
  let δ := D.pinDiameter (.inr (j,k)) R.xAux R.yAux
  have hd0 : H.A.dist R.xAux R.yAux ≤ δ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hd1 : (liftAux L D.strength).liftParentDist D.grid 0 R.xAux j.1 ≤ δ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  have hd2 : (liftAux L D.strength).liftParentDist D.grid 0 R.xAux k.1 ≤ δ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  have hδ : 0 ≤ δ := (dist_nonneg _ _ _).trans hd0
  exact aux_entry R order K a K' E r ha hK hK' hE hpoly hErr hL hn hsmall hest
    (.inr (j,k)) (R.xAux,τ) (R.yAux,η) (H.T.dist R.x R.y)
    (H.B.dist 0 j.1) (H.B.dist 0 k.1)
    (dist_nonneg _ _ _) (dist_nonneg _ _ _) (dist_nonneg _ _ _) hδ
    (by rw [← R.pair_dist]; linarith [Nat.cast_nonneg (α := ℝ) L])
    (R.source_dist j.1 |>.trans (add_le_add_left hd1 _))
    (R.source_dist k.1 |>.trans (add_le_add_left hd2 _))

/-- A folded polynomial weight retains both the quotient decay and a summable auxiliary weight. -/
theorem radial_pull (j : AuxCoarse D) :
    radial H.B 0 j 21 ≤
      radial H.U (H.T.blockOf D.grid H.U R.x) (pull D X i R.x j) 11 *
        radial H.B 0 j 10 := by
  have h := R.pull_dist j
  unfold radial
  rw [show (21:ℕ) = 11+10 by decide, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity [dist_nonneg H.B 0 j])
  apply pow_le_pow_left₀
  · positivity [dist_nonneg H.B 0 j]
  · apply inv_anti₀
    · linarith only [dist_nonneg H.U (H.T.blockOf D.grid H.U R.x) (pull D X i R.x j)]
    · linarith only [h]

noncomputable def out (j : LiftLabel (AuxCoarse D) n) : LiftLabel (X.Grp (i+1)) n :=
  (pull D X i R.x j.1,j.2)

open Classical in
private theorem fold_single (G M : ℝ) (hG : 0 ≤ G) (_hM : 0 ≤ M)
    (hm : ∑ j, radial H.B 0 j 10 ≤ M)
    (K : LiftLabel (AuxCoarse D) n → ℝ)
    (hK : ∀ j, |K j| ≤ G * radial H.B 0 j.1 21)
    (a : LiftLabel (X.Grp (i+1)) n) :
    |∑ j, if R.out j = a then K j else 0| ≤
      G * ((Fintype.card (Bg.RotPlane n) : ℝ)*M) *
        radial H.U (H.T.blockOf D.grid H.U R.x) a.1 11 := by
  classical
  let p := H.T.blockOf D.grid H.U R.x
  have hp := radial_nonneg H.U p a.1 11
  have h (j : LiftLabel (AuxCoarse D) n) :
      |if R.out j = a then K j else 0| ≤
        G * radial H.U p a.1 11 * radial H.B 0 j.1 10 := by
    split_ifs with hj
    · have he : pull D X i R.x j.1 = a.1 := congrArg Prod.fst hj
      refine (hK j).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hG
      simpa only [he] using R.radial_pull j.1
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg hG hp) (radial_nonneg _ _ _ _)
  calc
    _ ≤ ∑ j, |if R.out j = a then K j else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : LiftLabel (AuxCoarse D) n,
        G * radial H.U p a.1 11 * radial H.B 0 j.1 10 :=
      Finset.sum_le_sum fun j _ => h j
    _ = G * radial H.U p a.1 11 *
        ((Fintype.card (Bg.RotPlane n) : ℝ) * ∑ j, radial H.B 0 j 10) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    _ ≤ G * radial H.U p a.1 11 * ((Fintype.card (Bg.RotPlane n) : ℝ)*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
        (mul_nonneg hG hp)
    _ = _ := by ring

open Classical in
private theorem fold_pair (G M : ℝ) (hG : 0 ≤ G) (_hM : 0 ≤ M)
    (hm : ∑ j, radial H.B 0 j 10 ≤ M)
    (K : LiftLabel (AuxCoarse D) n → LiftLabel (AuxCoarse D) n → ℝ)
    (hK : ∀ j k, |K j k| ≤ G * radial H.B 0 j.1 21 * radial H.B 0 k.1 21)
    (a b : LiftLabel (X.Grp (i+1)) n) :
    |∑ j, ∑ k, if R.out j = a ∧ R.out k = b then K j k else 0| ≤
      G * ((Fintype.card (Bg.RotPlane n) : ℝ)*M)^2 *
        radial H.U (H.T.blockOf D.grid H.U R.x) a.1 11 *
        radial H.U (H.T.blockOf D.grid H.U R.x) b.1 11 := by
  classical
  let p := H.T.blockOf D.grid H.U R.x
  let U := radial H.U p a.1 11
  let V := radial H.U p b.1 11
  let W (j : LiftLabel (AuxCoarse D) n) := radial H.B 0 j.1 10
  have hU : 0 ≤ U := radial_nonneg _ _ _ _
  have hV : 0 ≤ V := radial_nonneg _ _ _ _
  have hW (j) : 0 ≤ W j := radial_nonneg _ _ _ _
  have h (j k : LiftLabel (AuxCoarse D) n) :
      |if R.out j = a ∧ R.out k = b then K j k else 0| ≤
        (G*U*V) * W j * W k := by
    split_ifs with hj
    · have he : pull D X i R.x j.1 = a.1 := congrArg Prod.fst hj.1
      have hf : pull D X i R.x k.1 = b.1 := congrArg Prod.fst hj.2
      have h₁ : radial H.B 0 j.1 21 ≤ U*W j := by
        simpa only [U, W, he] using R.radial_pull j.1
      have h₂ : radial H.B 0 k.1 21 ≤ V*W k := by
        simpa only [V, W, hf] using R.radial_pull k.1
      calc
        _ ≤ G * radial H.B 0 j.1 21 * radial H.B 0 k.1 21 := hK j k
        _ ≤ G * (U*W j) * (V*W k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h₁ hG) h₂
            (radial_nonneg _ _ _ _) (mul_nonneg hG (mul_nonneg hU (hW j)))
        _ = _ := by ring
    · rw [abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hG hU) hV) (hW j)) (hW k)
  have hmass : ∑ j, W j ≤ (Fintype.card (Bg.RotPlane n) : ℝ)*M := by
    unfold W
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    gcongr
  have hmass0 : 0 ≤ ∑ j, W j := Finset.sum_nonneg fun j _ => hW j
  calc
    _ ≤ ∑ j, ∑ k, |if R.out j = a ∧ R.out k = b then K j k else 0| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ k, (G*U*V) * W j * W k :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h j k
    _ = G*U*V*(∑ j, W j)^2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum, sq]
      ring
    _ ≤ G*U*V*((Fintype.card (Bg.RotPlane n) : ℝ)*M)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmass0 hmass _) (by positivity)
    _ = _ := by ring

open Classical in
theorem tensor_eq (order : ℕ) (τ η : Bg.RotPlane n) (S : PinSource (X.Grp (i+1)) n) :
    D.pinLocalTensor order X i R.q R.V S (R.x,τ) (R.y,η) =
      D.pinCutoff X i R.x R.y (H.s^20) H.s (2*H.s) R.q R.V *
      (match S with
      | .inl a => ∑ j, if R.out j = a then
          D.pinUncutTensor order R.Q R.W (.inl j) (R.xAux,τ) (R.yAux,η) else 0
      | .inr (a,b) => ∑ j, ∑ k, if R.out j = a ∧ R.out k = b then
          D.pinUncutTensor order R.Q R.W (.inr (j,k)) (R.xAux,τ) (R.yAux,η) else 0) := by
  unfold LiftStepData.pinLocalTensor
  simp only [Matrix.of_apply]
  rw [ite_eq_right (not_or_intro (not_lt.mpr R.close) R.support)]
  rfl

end TensorPatch

/-- The structural and remainder data for the fixed tensor inverse order. -/
structure TensorControl (H : Patch D X i) (order : ℕ) (K a K' E M : ℝ) (r : ℕ) : Prop where
  rate : 0 < a
  lead : 0 ≤ K
  rem : 0 ≤ K'
  poly : 0 ≤ E
  mass : 0 ≤ M
  weight : ∀ d ≥ 0, (1+d)^52 ≤ E * Real.exp (a*d)
  small_rem : K' * spinNoise D.strength * H.s^r * ((1+(L:ℝ))^52 * (1+H.s^13)^52) ≤ 1
  side_le : (L : ℝ) ≤ H.s
  dim_le : (n+1:ℝ) ≤ H.s
  small : spinNoise D.strength * (2*H.s^60) < 1
  estimate : TensorEstimate D order K a K' r
  aux_mass : ∑ j, radial H.B 0 j 10 ≤ M

noncomputable def tensorBudget (n L : ℕ) (K E M : ℝ) : ℝ :=
  (K*E*(1+(L:ℝ))^52+1) * (1+(Fintype.card (Bg.RotPlane n) : ℝ)*M)^2

namespace TensorControl

variable (H : Patch D X i) {order : ℕ} {K a K' E M : ℝ} {r : ℕ}
    (C : TensorControl H order K a K' E M r)

include C

theorem single (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x y : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n) :
    |D.pinLocalTensor order X i q V (.inl b) x y| ≤
      (spinNoise D.strength^2 * tensorBudget n L K E M * radial H.T x.1 y.1 10) *
        radial H.U (H.T.blockOf D.grid H.U x.1) b.1 11 := by
  classical
  let χ := D.pinCutoff X i x.1 y.1 (H.s^20) H.s (2*H.s) q V
  by_cases hc : H.s^13 < H.T.dist x.1 y.1 ∨ χ = 0
  · unfold LiftStepData.pinLocalTensor
    simp only [Matrix.of_apply]
    rw [ite_eq_left hc, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (by unfold tensorBudget; positivity [C.lead, C.poly, C.mass]))
      (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)
  push Not at hc
  let R : TensorPatch H := ⟨x.1,y.1,hc.1,q,V,hc.2⟩
  rw [show D.pinLocalTensor order X i q V (.inl b) x y =
      _ from R.tensor_eq order x.2 y.2 (.inl b)]
  let G := spinNoise D.strength^2*(K*E*(1+(L:ℝ))^52+1)*radial H.T x.1 y.1 10
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (sq_nonneg _)
    (by positivity [C.lead, C.poly])) (radial_nonneg _ _ _ _)
  have h := R.fold_single G M hG C.mass C.aux_mass
    (fun j => D.pinUncutTensor order R.Q R.W (.inl j) (R.xAux,x.2) (R.yAux,y.2))
    (R.aux_single order K a K' E r C.rate C.lead C.rem C.poly C.weight C.small_rem
      C.side_le C.dim_le C.small C.estimate x.2 y.2) b
  have hχ := R.cutoff_bounds
  rw [abs_mul, abs_of_nonneg hχ.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans (h.trans ?_)
  have hp : 0 ≤ (Fintype.card (Bg.RotPlane n) : ℝ)*M :=
    mul_nonneg (Nat.cast_nonneg _) C.mass
  have hpow : (Fintype.card (Bg.RotPlane n) : ℝ)*M ≤
      (1+(Fintype.card (Bg.RotPlane n) : ℝ)*M)^2 := by
      nlinarith only [hp, sq_nonneg ((Fintype.card (Bg.RotPlane n) : ℝ)*M)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hG)
    (radial_nonneg _ _ _ _)).trans_eq ?_
  dsimp only [G, tensorBudget, R]
  ac_rfl

theorem pair (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x y : LiftLabel (X.Grp i) n) (b c : LiftLabel (X.Grp (i+1)) n) :
    |D.pinLocalTensor order X i q V (.inr (b,c)) x y| ≤
      (spinNoise D.strength^2 * tensorBudget n L K E M * radial H.T x.1 y.1 10) *
        radial H.U (H.T.blockOf D.grid H.U x.1) b.1 11 *
        radial H.U (H.T.blockOf D.grid H.U x.1) c.1 11 := by
  classical
  let χ := D.pinCutoff X i x.1 y.1 (H.s^20) H.s (2*H.s) q V
  by_cases hc : H.s^13 < H.T.dist x.1 y.1 ∨ χ = 0
  · unfold LiftStepData.pinLocalTensor
    simp only [Matrix.of_apply]
    rw [ite_eq_left hc, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (by unfold tensorBudget; positivity [C.lead, C.poly, C.mass]))
      (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)) (radial_nonneg _ _ _ _)
  push Not at hc
  let R : TensorPatch H := ⟨x.1,y.1,hc.1,q,V,hc.2⟩
  rw [show D.pinLocalTensor order X i q V (.inr (b,c)) x y =
      _ from R.tensor_eq order x.2 y.2 (.inr (b,c))]
  let G := spinNoise D.strength^2*(K*E*(1+(L:ℝ))^52+1)*radial H.T x.1 y.1 10
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg (sq_nonneg _)
    (by positivity [C.lead, C.poly])) (radial_nonneg _ _ _ _)
  have h := R.fold_pair G M hG C.mass C.aux_mass
    (fun j k => D.pinUncutTensor order R.Q R.W (.inr (j,k)) (R.xAux,x.2) (R.yAux,y.2))
    (R.aux_pair order K a K' E r C.rate C.lead C.rem C.poly C.weight C.small_rem
      C.side_le C.dim_le C.small C.estimate x.2 y.2) b c
  have hχ := R.cutoff_bounds
  rw [abs_mul, abs_of_nonneg hχ.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans (h.trans ?_)
  have hp : 0 ≤ (Fintype.card (Bg.RotPlane n) : ℝ)*M :=
    mul_nonneg (Nat.cast_nonneg _) C.mass
  have hpow : ((Fintype.card (Bg.RotPlane n) : ℝ)*M)^2 ≤
      (1+(Fintype.card (Bg.RotPlane n) : ℝ)*M)^2 :=
    pow_le_pow_left₀ hp (by linarith only) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hG) (radial_nonneg _ _ _ _))
    (radial_nonneg _ _ _ _)).trans_eq ?_
  dsimp only [G, tensorBudget, R]
  ac_rfl

end TensorControl

end SigmaModel.PinLocalBoundsAux

