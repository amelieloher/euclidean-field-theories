module

public import SigmaModel.Proofs.Exp.WeightFactor.RawFactorActual
public import SigmaModel.Proofs.Exp.IntegralBase.SelectionTransfer

/-! # Uniform optional factor modulus on the selection's cutoff extension (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical Filter IntegralBase
open scoped Matrix Topology

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {𝕜 : Type} [RCLike 𝕜]

/-- The raw exponent is bounded on the active cutoff, including the zero-parameter chart. -/
theorem raw_exponent_bound {X : StepOn 𝕜 n G G'} {D : ℝ} (h : FactorBounds X D)
    (s : StepState n G G') (k : TermKind) (o : G') (P : Finset G')
    (r j : ℕ) (hr : r ≤ 8) (hno : ¬hasOutput s.m ∨ (r = 0 ∧ j = 0))
    (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u'*‖v‖)
    (hB : X.supp (.term k o P 0) ⊆ s.B) (hgood : X.IsGood s (X.supp (.term k o P 0)))
    (hs : X.IsSmall s (wide X.g X.T' X.M 10 (X.place (.term k o P 0)))) :
    LiftFlatScore.JetAt r (fun z => X.expo {s with V := rotateSpins A z s.V} k o P) 0
      ((max 1 (j:ℝ))^r) := by
  rcases hno with hno|⟨rfl,rfl⟩
  · have H := (h.kind k).jet s o P hB hgood hs hno
    have H' : SigmaModel.JetAt r X.u' (fun V => X.expo {s with V := V} k o P)
        s.V (h.w k o P) :=
      ⟨fun m A => (H.1 m A).of_le (by exact_mod_cast hr),fun m hm A hA => H.2 m (hm.trans hr) A hA⟩
    have hh := rotation_op_jet H' A hA ((h.kind k).nonneg o P)
    exact hh.mono ((mul_le_mul_of_nonneg_right (h.one k o P) (by positivity)).trans_eq (one_mul _))
  · apply singleton_jet
    simpa only [rotate_zero,pow_zero] using ((h.kind k).value s o P hB hgood hs).trans (h.one k o P)

/-- A cutoff jet has an upper bound fixed by the geometry, order and common cutoff constant. -/
theorem att_jet_bound {X : StepOn 𝕜 n G G'} {D : ℝ} (h : FactorBounds X D)
    (s : StepState n G G') (P : Finset G') {r j : ℕ} (hr : r ≤ 8)
    (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u'*‖v‖) :
    LiftFlatScore.JetAt r (fun z => X.att {s with V := rotateSpins A z s.V} P) 0
      ((max 1 (D*(j+1 : ℝ)*(X.free s.B s.m).card))^r) := by
  obtain ⟨hs,hb⟩ := IntegralBase.att_jets X s (h.cut s) hr P A hA
  have hD := (h.cut s).one_le
  refine ⟨hs,fun k hk => (hb k hk).trans ?_⟩
  exact (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hk)

namespace PairParameters

variable (p : PairParameters n G G')

/-- A scalar cast of the real optional-factor modulus works uniformly for every RCLike field. -/
theorem termActual (h : p.Angles) {K D Dw : ℝ} (hK : p.Budget K)
    (hW : p.WalkBudget Dw K) (hDw : 0 ≤ Dw) (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬hasOutput p.marks ∨ (r = 0 ∧ j = 0)) (C : Finset (StepLabel G G'))
    (k : TermKind) (o : G') (P : Finset G') (i : Fin 3)
    (hl : StepLabel.term k o P i ∈ C) :
    ∃ L ≥ 0, ∀ {𝕜 : Type} [RCLike 𝕜] (b : PairFactors p C D Dw 𝕜)
      (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      b.Y.GoodOutput C V →
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      LiftFlatScore.JetAt r (fun z => b.X.factor ⟨p.region,p.marks,rotateSpins A z V,q⟩
        (.term k o P i)-b.Y.factor ⟨p.region,p.marks,rotateSpins A z V,q⟩ (.term k o P i))
        0 (L*b.data.t) := by
  by_cases hk : k = .smooth
  · subst k
    refine ⟨0,le_rfl,fun {𝕜} [RCLike 𝕜] b V q A _ _ => ?_⟩
    have hz : (fun z => b.X.factor ⟨p.region,p.marks,rotateSpins A z V,q⟩
        (.term .smooth o P i)-b.Y.factor ⟨p.region,p.marks,rotateSpins A z V,q⟩
          (.term .smooth o P i)) = fun _ => 0 := by
      funext z
      rw [b.common.smooth_factor,sub_self]
    rw [hz,zero_mul]
    simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:𝕜) (0:Fin j → ℝ)
  obtain ⟨L,hL,H⟩ := p.exponentActual h hK hW hDw r j hr hj hno C k o P i hk hl
  let B := (max 1 (j:ℝ))^r
  let D' := (max 1 (D*(j+1 : ℝ)*p.freeCount))^r
  obtain ⟨C',hC',H'⟩ := power_factor_difference (𝕜 := ℝ) (E := Fin j → ℝ) r i B D'
    (by dsimp [B]; positivity) (by dsimp [D']; positivity)
  refine ⟨C'*L,by positivity,fun {𝕜} [RCLike 𝕜] b V q A hV hA => ?_⟩
  let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
  let t := fun z => {s with V := rotateSpins A z V}
  by_cases hs : b.X.IsSmall s (wide b.X.g b.X.T' b.X.M 10 (b.X.place (.term k o P 0)))
  · have hs' : b.Y.IsSmall s (wide b.Y.g b.Y.T' b.Y.M 10 (b.Y.place (.term k o P 0))) := by
      rw [b.common.same]; exact hs
    have hAX : UnitDirections b.X A := by rw [UnitDirections,b.angleX]; exact hA
    have hAY : UnitDirections b.Y A := by rw [UnitDirections,b.angleY]; exact hA
    have hX := raw_exponent_bound b.boundsX s k o P r j hr hno A hAX
      (b.supportX (.term k o P i) hl) (b.goodX V q hV (.term k o P i) hl) hs
    have hY := raw_exponent_bound b.boundsY s k o P r j hr hno A hAY
      (b.supportY (.term k o P i) hl) (b.goodY V q hV (.term k o P i) hl) hs'
    have hfx : LiftFlatScore.JetAt r (fun z => b.data.X.expo (t z) k o P) 0 B := by
      apply real_jet_of_cast (𝕜 := 𝕜)
      simpa only [← b.realX,← expo_real_cast b.X _ k o P hk,t,B] using hX
    have hfy : LiftFlatScore.JetAt r (fun z => b.data.Y.expo (t z) k o P) 0 B := by
      apply real_jet_of_cast (𝕜 := 𝕜)
      simpa only [← b.realY,← expo_real_cast b.Y _ k o P hk,t,B] using hY
    have hcut := att_jet_bound b.boundsX s (b.X.place (.term k o P i)) hr A hAX
    have hcut' : LiftFlatScore.JetAt r
        (fun z => b.X.att (t z) (b.X.place (.term k o P i))) 0 D' := by
      simpa only [t,s,D',freeCount,b.geomX.free] using hcut
    have HH := H' _ _ _ (L*b.data.t) hfx hfy hcut' (H b V q A hV hA)
    have HH' := cast_real_jet (𝕜 := 𝕜) HH
    have he : b.Y.place (.term k o P i) = b.X.place (.term k o P i) :=
      (b.geomY.place _).trans (b.geomX.place _).symm
    have hx (z : Fin j → ℝ) : b.X.expo (t z) k o P = (b.data.X.expo (t z) k o P : 𝕜) := by
      rw [← b.realX]
      exact expo_real_cast b.X (t z) k o P hk
    have hy (z : Fin j → ℝ) : b.Y.expo (t z) k o P = (b.data.Y.expo (t z) k o P : 𝕜) := by
      rw [← b.realY]
      exact expo_real_cast b.Y (t z) k o P hk
    have eq : (fun z => b.X.factor (t z) (.term k o P i) -
        b.Y.factor (t z) (.term k o P i)) =
        fun z => (b.X.att (t z) (b.X.place (.term k o P i)) : 𝕜) *
          (StepOn.powerPart i (b.data.X.expo (t z) k o P) : ℝ) -
          (b.X.att (t z) (b.X.place (.term k o P i)) : 𝕜) *
          (StepOn.powerPart i (b.data.Y.expo (t z) k o P) : ℝ) := by
      funext z
      simp only [StepOn.factor,he,← b.common.att,hx,hy,powerPart_cast]
    change LiftFlatScore.JetAt r (fun z => b.X.factor (t z) (.term k o P i) -
      b.Y.factor (t z) (.term k o P i)) 0 _
    rw [eq]
    simpa only [RCLike.ofReal_real_eq_id,id_eq,RCLike.ofReal_sub,RCLike.ofReal_mul,
      mul_assoc] using HH'
  · exact (zero_cutoff_difference b.common s A k o P i b.boundsX.angle b.boundsX.Kc hs).mono
      (by have ht := b.data.nonneg; positivity)

end PairParameters
end SigmaModel.WeightFactor

