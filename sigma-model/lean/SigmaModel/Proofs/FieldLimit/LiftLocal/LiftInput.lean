module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Core
public import SigmaModel.Proofs.FieldLimit.LiftLocal.RegularBounds
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Majorized
public import SigmaModel.Proofs.Point.Copy.Closed.PointProjectCopy
public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceFactorTwo
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient

/-! FieldLiftLocal, L7999–L8012: prepare the regular-history inputs of the copy telescope. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

/-- Regular-history estimates needed by the lifted-copy comparison. -/
structure FieldLiftData (n L J k : ℕ) [NeZero L] (T : ℕ → ℕ) [∀ i, NeZero (T i)]
    (φ : ℝ → ℝ) (b S Ag : ℕ → ℝ) (β r m p q ρ₁ Cp Cg Cch Cs Cr : ℝ)
    (D : ℕ → LiftStepData n L) (a : Site (T 0) (T 0)) (j : ℕ) : Prop where
  beta_pos : 0 < β
  m_one : 1 ≤ m
  strength : 1 ≤ S k
  m_bound : m ≤ L*S k^(1/6 : ℝ)
  length : r = m*(L : ℝ)^k
  depth : k ≤ J
  positive : ∀ i ≤ k, 0 < S i
  scale_sum : m*(m⁻¹^2+m⁻¹/Real.sqrt (S k))*
    (∑ i ∈ Finset.range k, Real.sqrt (S i/S k)*ρ₁^(k-i-1)) ≤ Cs*(1+L)/m
  period : 3 ≤ T 0
  fits : 2*L^k ≤ T 0
  weight_period : 32*m^2 < T k
  compatible : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J
  regular : ∀ i < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b i
  chord : ∀ x : (rectChain T T).Grp k, ∀ i : Fin 2, eLpNorm (fun h :
    (rectChain T T).LocHistory J n => (h ⟨k,by omega⟩
      (x+((rectChain T T).per k).step i) : Amb n) - h ⟨k,by omega⟩ x)
      (ENNReal.ofReal q) ((rectChain T T).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) ≤
      ENNReal.ofReal (Cch/Real.sqrt (S k))
  smooth : ∀ i < k, LiftSmoothKernel ((D i).kernel (rectChain T T) i)
  kernel_range : ∀ i < k, ∀ q V x y, (D i).kernel (rectChain T T) i q V x y ≠ 0 →
    (rectChain T T).liftParentDist (ordinaryGrid φ L) i x.1 y.1 ≤ Real.log (b i)^18
  collar : (∑ i ∈ Finset.range k, (L : ℝ)^i*(L+Real.log (b i)^18)) ≤
    (L : ℝ)^k*Cr*Real.log (2+S k)^18
  gradient : ∀ F : LiftLabel ((rectChain T T).Grp k) n → (rectChain T T).LocHistory J n → ℝ,
    let ν := (rectChain T T).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J
    (∀ a, MemLp (F a) (ENNReal.ofReal q) ν) → ∀ i < k,
      Bg.MixedNorm.squareNorm ν q
        (fun x h => liftAtSite (fun d => delta D (fun _ => ordinaryGrid φ L) k F i d h) x) ≤
        Cg*ρ₁^(k-i-1)*(L : ℝ)^(k-i)*
          Bg.MixedNorm.squareNorm ν q
            (liftSpatialGrad ((rectChain T T).per k).step
              (fun x h => liftAtSite (fun d => F d h) x))
  copies : CopyBudget (T := T) (n := n) (L := L) (φ := φ) (J := J) (k := k) b β p q Cp S a j

/-- Select the lift and projection constants before the history and profile. -/
theorem lift_inputs (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
      (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cf →
    ∀ P Dlog M₀ : ℝ, 1000 ≤ P → 0 < M₀ →
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (d : ℕ → ℕ) (c₁ C₁ : ℝ), 0 < c₁ → c₁ ≤ C₁ →
    ∀ p : ℝ, 2 < p →
    ∃ q Cp Cg Cch Cs Cr ρ₁ : ℝ, p ≤ q ∧ 0 < Cp ∧ 0 < Cg ∧ 0 ≤ Cch ∧ 0 < Cs ∧
      0 < Cr ∧ 0 < ρ₁ ∧
    ∀ Jorder : ℕ, ∀ Cjet : ℕ → ℝ,
    ∃ P₀ : ℝ, 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ (cg cs Cst : ℝ) (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef)
        (β r B : ℝ) (b S : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (J : ℕ) (T : ℕ → ℕ) [∀ i, NeZero (T i)],
      let s : StepScales n := ⟨L,H,P,Dlog,gridTop n L H β⟩
      RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b S Y κ Cf O ε →
      IsRemaining n β r B → B₀ ≤ B →
      let k := fieldLevel L r B
      let m := fieldSide L r B
      LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b S Y T T J k →
      ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ Ag F σ A d c₁ C₁ Jorder k Cjet b κ Cf →
      ∀ (a : Site (T 0) (T 0)) (j : ℕ), B₀ ≤ S j →
      LocMarginAt L s.N k j (T 0) (T 0) (S k) Pper →
      FieldLiftData n L J k T φ b S Ag β r m p q ρ₁ Cp Cg Cch Cs Cr D a j := by
  obtain ⟨L₁,_,hPoint⟩ := PointProjectCopy.proof n hn φ Ag F hφ
  obtain ⟨L₂,_,hTwo⟩ := CostTraceFactorTwo.proof n hn
  obtain ⟨L₇,hGrad⟩ := LiftGradient.proof n hn φ Ag F
  obtain ⟨L₉,_,hChord⟩ := CostFixedPrediction.chord_bounds n hn φ Ag F
  refine ⟨4+L₁+L₂+L₇+L₉,by omega,?_⟩
  intro L _ hL hd K A σ hA hr κ Cf hf hbase htower P Dlog M₀ hP hM
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨H₂,hH₂,hTwo⟩ := hTwo L (by omega) hd
  refine ⟨max 2 H₂,le_max_left _ _,?_⟩
  intro H hH d c₁ C₁ hc₁ hcC p hp
  have hH' : 2 ≤ H := (le_max_left _ _).trans hH
  obtain ⟨ρ₁,Hl,hρ₁,hρ₂,hHl,hGrad⟩ := hGrad L hL₂ (by omega) σ A d c₁ C₁
    (fun x hx => (hr.2.2.2.2.2 0 x hx).1) hA hc₁ hcC
  obtain ⟨Cg,hCg,hDelta⟩ := delta_gradient n ρ₁ Hl hρ₁ hρ₂ hHl
  obtain ⟨Cs,hCs,hScale⟩ := FieldLiftScaleSum.proof (increment n L) ρ₁
    (le_max_left _ _) hρ₁ hρ₂
  obtain ⟨Cr,hCr,hRange⟩ := collar_range n L M₀ hL₂ hM.le
  obtain ⟨q,Cp,P₁,hq,hCp,hP₁,hPoint⟩ := hPoint L (by omega) hd K A σ hr
    P Dlog H M₀ p hA hP hH' hM hp
  obtain ⟨B₂,hB₂,hTwo⟩ := hTwo H ((le_max_right _ _).trans hH) p 1 hp.le le_rfl
  let pq := 2*(1+⌈q⌉₊)
  have hpq : q ≤ pq := by
    have h := Nat.le_ceil q
    dsimp [pq]; push_cast; linarith
  obtain ⟨Cch,P₉,hCch,hP₉,hChord⟩ := hChord L (by omega) hd K A σ κ Cf hr hf hbase
    htower P Dlog M₀ H hP hM hH' pq ⟨1+⌈q⌉₊,by omega⟩ (by dsimp [pq]; omega)
  refine ⟨q,Cp,Cg,Cch,Cs,Cr,ρ₁,hq,hCp,hCg,hCch,hCs,hCr,hρ₁,?_⟩
  intro Jorder Cjet
  obtain ⟨bg,_,hGrad⟩ := hGrad Jorder Cjet
  obtain ⟨Bsm,hBsm,hSmooth⟩ := PointReturn.smooth_range_family hn hL₂ hr hc₁ hcC
    (P := P) (D := Dlog) hH' hM Jorder Cjet
  obtain ⟨Bmaj,hBmaj,hMajor⟩ := majorized_family hn hL₂ hr (P := P) (Dlog := Dlog)
    hH' hM Jorder Cjet ρ₁ Hl bg hGrad
  refine ⟨31+P₁+P₉,by positivity,?_⟩
  intro Pper hPper
  have hP31 : 31 ≤ Pper := by linarith
  obtain ⟨B₁,hB₁,hPoint⟩ := hPoint Pper (by linarith)
  obtain ⟨B₉,hB₉,hChord⟩ := hChord Pper (by linarith)
  let B₀ := 3+B₁+B₂+B₉+Bsm+Bmaj+32*(L : ℝ)^2
  have hB₀ : 1 < B₀ := by dsimp [B₀]; linarith [sq_nonneg (L : ℝ)]
  refine ⟨B₀,hB₀,?_⟩
  intro cg cs Cst O ε β r B b S Y J T _ s hs hrem hB k m hist D hD a j hSj hmar
  have hkN : k ≤ s.N := hmar.1.le.trans hmar.2.1
  have hkJ : k < J := hist.2.2.2.2.1
  have hβ : 0 < β := by linarith [hs.beta_ge,hH']
  obtain ⟨hm,hBk,hmSk⟩ := field_scale_bounds hn hL₂ (hB₀.le.trans hB) hrem
    (hs.strength k hkN).2.1
  have hSk0 := hB.trans hBk
  have hSk : 1 ≤ S k := hB₀.le.trans hSk0
  have hSkb : 32*(L : ℝ)^2+1 ≤ S k := by dsimp [B₀] at hSk0; linarith
  have sc := scaleBounds hn hL₂ hH' hist.1 hmar.2.1 (hB₀.le.trans hSj)
  have hc : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hs.grid]; exact hist.2.1.compatible
  have hreg := regular_history_steps hn hL₂ hr hH' hist
  have hreg' : ∀ i < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b i := by
    rw [hs.grid] at hreg; exact hreg
  have hT := weight_period hL₂ hkJ.le hc hm hSkb hmSk (by linarith) hmar
  have ht : 3 ≤ T 0 := hist.2.2.1
  have win := window_of_margin hL₂ hmar ht
  have hS i (hi : i ≤ k) : 0 < S i := by linarith [sc.strength i (hi.trans hmar.1.le)]
  have hSum := hScale k L m (S k) S hm hSk hmSk rfl (fun i hi => by
    refine ⟨hS i hi,?_⟩
    simpa [Nat.cast_sub hi] using sc.growth i k hi hmar.1.le)
  have hrm : r = m*(L : ℝ)^k := by dsimp [m,fieldSide]; field_simp; rfl
  have hSmooth' i (hi : i < k) := hSmooth hP31
    (by dsimp [B₀] at hSj; linarith [sq_nonneg (L : ℝ)]) hist hmar D hD i hi
  have hMaj' := hMajor hP31 (by dsimp [B₀] at hSj; linarith [sq_nonneg (L : ℝ)])
    hist hmar D hD
  have hGrad' F (hF : ∀ a, MemLp (F a) (ENNReal.ofReal q)
      ((rectChain T T).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J)) i (hi : i < k) :=
    (hDelta L φ hφ hL₂ (rectChain T T) J k hkJ.le (fun i hi => hc i (hi.trans hkJ)) D
      (fun i hi => (hSmooth' i hi).1)
      hMaj' _ q (by linarith) F hF i hi).2
  have hch i (x : (rectChain T T).Grp k) : eLpNorm (fun h :
      (rectChain T T).LocHistory J n => (h ⟨k,by omega⟩
        (x+((rectChain T T).per k).step i) : Amb n) - h ⟨k,by omega⟩ x)
      (ENNReal.ofReal q) ((rectChain T T).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) ≤
        ENNReal.ofReal (Cch/Real.sqrt (S k)) := by
    have hb := hChord s β b S Y J k T T hist
      (by dsimp [B₀] at hSk0; linarith [sq_nonneg (L : ℝ)]) k le_rfl
      ⟨k,hkJ⟩ le_rfl (Sum.inl (x,i))
    rw [hs.grid] at hb
    let : IsProbabilityMeasure ((rectChain T T).locHistoryLaw (n := n)
        (fun _ => ordinaryGrid φ L) b β J) :=
      (LocHistoryMarginals.proof n hn _ Ag b β J _ hc hreg').1
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans hb
  have past : FormCalc.IsCostPast n L β 1 p S j := fun i hi =>
    hTwo β hs.beta_ge j hmar.2.1 S (fun i hi => (hs.strength i (hi.trans hmar.2.1)).2.1)
      (by dsimp [B₀] at hSj; linarith [sq_nonneg (L : ℝ)]) i (by omega)
  have hpoint : CopyBudget (T := T) (n := n) (L := L) (φ := φ) (J := J) (k := k)
      b β p q Cp S a j := by
    intro i hi F hF hFm hFs
    have hh := hPoint s β b S Y κ Cf J T hf hbase htower hβ i k j hi
      (by dsimp [B₀] at hSj; linarith [sq_nonneg (L : ℝ)]) hist hmar past a
    rw [hs.grid] at hh
    exact projected_copy_bound _ b β p q (Cp*(L : ℝ)^i*Real.sqrt (S i/β)) i j a
      (fun F hF hFm hFs => let h := hh F hF hFm hFs; h.1.trans h.2) F hF hFm hFs
  exact ⟨hβ,hm,hSk,hmSk,hrm,hkJ.le,hS,hSum,ht,win.2.2.2.1,hT,hc,hreg',
    fun x i => hch i x,fun i hi => (hSmooth' i hi).1,fun i hi q V x y => (hSmooth' i hi).2 x y q V,
    hRange sc hmar.1.le,hGrad',hpoint⟩

end SigmaModel.FieldLiftLocalAux
