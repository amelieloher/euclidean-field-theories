module

public import SigmaModel.Proofs.Lift.ErrorApprox.StepEstimate
public import SigmaModel.Proofs.Lift.ErrorApprox.Column

/-! Absorption of the column size and exceptional tail at every moment, L4066–L4068. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix
namespace SigmaModel.LiftErrorApproxProof

open Classical in
theorem finish_estimate {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ) (hc : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i.val+1)) n) (hU : LiftSmoothKernel U)
    (α : LiftLabel (X.Grp (i.val+1)) n) (S : Finset (LiftLabel (X.Grp i) n))
    (Ahat : Config (X.Grp i) n → ℝ)
    (hAhat : ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q, F (Bg.ambientConfig q) = Ahat q)
    (G : Config (X.Grp i) n → Config (X.Grp (i.val+1)) n → Prop)
    (hopen : ∀ V, IsOpen {q | G q V})
    (hG : MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i.val+1)) n | G p.1 p.2})
    (p : ℝ≥0) (hp : 1 ≤ p) (M : ℝ) (hM : 0 < M)
    (E Dpow : ℕ) (NC Kcoef Cscore KJ KG CA Qcoef : ℝ)
    (hNC : 0 < NC) (hK : 0 < Kcoef) (hCscore : 0 < Cscore)
    (hKJ : 0 < KJ) (hKG : 0 < KG) (hCA : 0 < CA) (hQ : 0 < Qcoef)
    (hb : 1 ≤ b i) (hnextB : b (i.val+1) ≤ 2*b i)
    (hcard : (S.card:ℝ) ≤ NC*b i)
    (hsupport : ∀ x ∉ S, ∀ q V, U q V x α = 0)
    (hcoef : ∀ x q V, |U q V x α| ≤ Kcoef)
    (hscore : ∀ x : LiftLabel (X.Grp i) n,
      StronglyMeasurable (liftBasisDeriv x (fun q => X.locAction g b β i q - Ahat q)) ∧
      eLpNorm (liftBasisDeriv x (fun q => X.locAction g b β i q - Ahat q)) p
        (X.locMarginal g b β i) ≤ ENNReal.ofReal (Cscore*(b i)^(-M-2)))
    (hnext : ∀ V, |liftBasisDeriv α (X.locAction g b β (i.val+1)) V| ≤ CA*b (i.val+1))
    (hZ : ∀ q V, |X.liftError g b β i U (Pi.single α 1) q V| ≤ KG*(b i)^E)
    (hgood :
      let f := fun q V => liftJointDiv
        (fun q V => Ahat q - Real.log (X.locTransition g b i q V)) U (Pi.single α 1) q V
      ∀ V, ∃ d : ℝ, ∀ q, G q V →
        |f q V-d| ≤ KJ*(b i)^(-M) ∧ |d| ≤ KJ*(b i)^Dpow)
    (hprob : X.locHistoryLaw (n := n) g b β J {q | ¬G (q i.castSucc) (q i.succ)} ≤
      ENNReal.ofReal (Qcoef*(b i)^(-((((max E (max Dpow 1):ℕ):ℝ)+M)*(p:ℝ))))) :
    ∃ out : Config (X.Grp (i.val+1)) n → ℝ,
      MemLp out p (X.locMarginal g b β (i.val+1)) ∧
      let r := fun q : X.LocHistory J n =>
        X.liftError g b β i U (Pi.single α 1) (q i.castSucc) (q i.succ) - out (q i.succ)
      MemLp r p (X.locHistoryLaw g b β J) ∧
      eLpNorm r p (X.locHistoryLaw g b β J) ≤
        ENNReal.ofReal ((NC*Kcoef*Cscore+2*KJ+(KG+2*KJ+2*CA)*Qcoef^(1/(p:ℝ)))*(b i)^(-M)) := by
  let e := max E (max Dpow 1)
  let R := ((e:ℝ)+M)*(p:ℝ)
  let f q V := liftJointDiv (fun q V => Ahat q - Real.log (X.locTransition g b i q V))
    U (Pi.single α 1) q V
  have hb0 : 0 < b i := zero_lt_one.trans_le hb
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hpow (k : ℕ) (hk : k ≤ e) : (b i)^k ≤ (b i)^e := pow_le_pow_right₀ hb hk
  have hbpow : b i ≤ (b i)^e := by
    simpa using hpow 1 ((le_max_right Dpow 1).trans (le_max_right E (max Dpow 1)))
  have hpowM : (b i)^(-M) ≤ (b i)^e := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith [Nat.cast_nonneg (α := ℝ) e])
  have hbase : (∀ q V, G q V → |f q V| ≤ 2*KJ*(b i)^e) ∧
      ∀ q q' V, G q V → G q' V → |f q V-f q' V| ≤ 2*KJ*(b i)^(-M) := by
    constructor
    · intro q V h
      obtain ⟨d,hd⟩ := hgood V
      obtain ⟨ha,hb'⟩ := hd q h
      have hh := abs_add_le (f q V-d) d
      rw [sub_add_cancel] at hh
      exact hh.trans ((add_le_add
        (ha.trans (mul_le_mul_of_nonneg_left hpowM hKJ.le))
        (hb'.trans (mul_le_mul_of_nonneg_left
          (hpow Dpow ((le_max_left ..).trans (le_max_right ..))) hKJ.le))).trans_eq (by ring))
    · intro q q' V h h'
      obtain ⟨d,hd⟩ := hgood V
      have hh := abs_sub (f q V-d) (f q' V-d)
      rw [sub_sub_sub_cancel_right] at hh
      exact hh.trans ((add_le_add (hd q h).1 (hd q' h').1).trans_eq (by ring))
  have hnext' (V) : |liftBasisDeriv α (X.locAction g b β (i.val+1)) V| ≤
      2*CA*(b i)^e := (hnext V).trans
    ((mul_le_mul_of_nonneg_left (hnextB.trans
      (mul_le_mul_of_nonneg_left hbpow (by norm_num : 0 ≤ (2:ℝ)))) hCA.le).trans_eq (by ring))
  have hz (q V) := (hZ q V).trans (mul_le_mul_of_nonneg_left (hpow E (le_max_left ..)) hKG.le)
  obtain ⟨out,hout,hrmem,hnorm⟩ := estimate hn X g b β Ag hc hr i U hU α S Ahat hAhat G
    hopen hG p hp Kcoef (Cscore*(b i)^(-M-2)) (2*KJ*(b i)^(-M)) (2*KJ*(b i)^e)
    (KG*(b i)^e) (2*CA*(b i)^e) (Qcoef*(b i)^(-R))
    hK.le (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hsupport hcoef hscore hnext' hz hbase hprob
  refine ⟨out,hout,hrmem,hnorm.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hscoreB : (S.card:ℝ)*Kcoef*(Cscore*(b i)^(-M-2)) ≤
      NC*Kcoef*Cscore*(b i)^(-M) := by
    calc
      _ ≤ NC*b i*Kcoef*(Cscore*(b i)^(-M-2)) := by gcongr
      _ = NC*Kcoef*Cscore*((b i)^(1:ℝ)*(b i)^(-M-2)) := by rw [Real.rpow_one]; ring
      _ = NC*Kcoef*Cscore*(b i)^(-M-1) := by
        rw [← Real.rpow_add hb0]
        congr 2
        ring
      _ ≤ _ := by gcongr; linarith
  have hpw : (Qcoef*(b i)^(-R))^(1/(p:ℝ)) =
      Qcoef^(1/(p:ℝ))*(b i)^(-(e:ℝ)-M) := by
    rw [Real.mul_rpow hQ.le (by positivity),← Real.rpow_mul hb0.le]
    congr 2
    dsimp [R]
    field_simp
    ring
  rw [hpw]
  have hmul : (b i)^e * (b i)^(-(e:ℝ)-M) = (b i)^(-M) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hb0]
    congr 1
    ring
  calc
    _ ≤ NC*Kcoef*Cscore*(b i)^(-M)+2*KJ*(b i)^(-M)+
      (KG*(b i)^e+2*KJ*(b i)^e+2*CA*(b i)^e)*
        (Qcoef^(1/(p:ℝ))*(b i)^(-(e:ℝ)-M)) :=
      add_le_add (add_le_add hscoreB le_rfl) le_rfl
    _ = _ := by
      rw [show KG*(b i)^e+2*KJ*(b i)^e+2*CA*(b i)^e =
        (KG+2*KJ+2*CA)*(b i)^e by ring]
      rw [show (KG+2*KJ+2*CA)*(b i)^e*(Qcoef^(1/(p:ℝ))*(b i)^(-(e:ℝ)-M)) =
        (KG+2*KJ+2*CA)*Qcoef^(1/(p:ℝ))*((b i)^e*(b i)^(-(e:ℝ)-M)) by ring,hmul]
      ring

end SigmaModel.LiftErrorApproxProof
