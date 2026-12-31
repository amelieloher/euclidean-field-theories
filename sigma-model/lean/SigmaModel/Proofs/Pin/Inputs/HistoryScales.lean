module

public import SigmaModel.Proofs.Pin.Inputs.HistoryResult
public import SigmaModel.Proofs.Pin.Inputs.ScoreOrders

/-! Scale comparisons and the unit-column identification in the final history
of L4683 and L4699–L4707. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg LiftProductError SpinPredictionBounds Classical
open scoped ENNReal Matrix

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}

/-- The choice of decidable equality does not change a unit column. -/
theorem single_eq_pinBasis {I : Type} [DecidableEq I] (a : I) :
    (Pi.single a (1:ℝ)) = pinBasis a := by
  unfold pinBasis
  congr 1
  exact Subsingleton.elim _ _

theorem score_from_product (i : Fin J) (l : ℕ) (hil : i.val < l)
    (a' : LiftLabel (X.Grp l) n) (p E : ℝ)
    (h : let v := fun z : X.LocHistory J n =>
          X.liftHistoryProduct R.lift (i.val+1) (l-(i.val+1)) z *ᵥ
            cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
              (show l = i.val+1+(l-(i.val+1)) by omega)) (Pi.single a' 1)
         eLpNorm (X.liftHistoryError R.lift R.grid R.strength R.beta i v)
           (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal E) :
    eLpNorm (fun q => X.pinScore R.lift R.grid R.strength R.beta i l q a')
      (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal E := by
  rw [pinScore_column R i l hil a']
  unfold LiftProductError.column
  simp only [dite_eq_left (show i.val+1 ≤ l by omega)]
  exact h

variable {k : Fin (J+1)} {φ : ℝ → ℝ} {ρ H₀ : ℝ}

theorem radius_of_scales (H : KernelData R X k φ ρ H₀)
    (hL : 2 ≤ L) (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (B : ℕ → ℝ) (Cr : ℝ)
    (hr : ∃ r : ℕ → ℝ, 0 ≤ r k ∧
      (∀ i < k.val, r (i+1) + (L:ℝ)^i * (Real.log (R.strength i)^22 + L + 2) ≤ r i) ∧
      ∀ i ≤ k.val, r i ≤ Cr*(L:ℝ)^k.val*(1+Real.log (B k))^30) :
    PinRangeAt R X B k A S Cr := by
  obtain ⟨r,hr0,hrs,hrbound⟩ := hr
  exact range_at_of_radii H S r hL hr0 (fun i hi => by rw [H.match_strength i hi]; exact hrs i hi)
    A hA.2.2.2 B Cr hrbound

/-- The coefficient data available for every stopping level, on the same actual history. -/
structure HistoryInputs (R : PinRun n L) (X : TorusChain) (B : ℕ → ℝ)
    (m₀ : ℕ) (φ : ℝ → ℝ) (ρ H₀ p a M₀ Cg C₂g Kl Kv Ks : ℝ) : Prop where
  kernel : ∀ k : Fin (J+1), k.val ≤ m₀ → KernelData R X k φ ρ H₀
  B_large : ∀ i ≤ m₀, 2*M₀+4 ≤ B i
  positive : ∀ i ≤ J, 1 ≤ R.strength i
  anti : ∀ i l, i ≤ l → l ≤ m₀ → B l ≤ B i
  remaining : ∀ i ≤ m₀, IsRemaining n R.beta ((L:ℝ)^i) (B i) ∧ |R.strength i-B i| ≤ M₀
  log26 : ∀ i ≤ m₀, Real.log (R.strength i)^26 ≤ B i
  growth : ∀ (k : Fin (J+1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
    PinGrowthAt R X B k A p Cg
  growth2 : ∀ (k : Fin (J+1)), k.val ≤ m₀ → ∀ S A, PinStart X k S A →
    PinGrowthAt R X B k A (2*p) C₂g
  vertical : ∀ (i : Fin J), i.val < m₀ →
    Nonempty (VerticalControl R X i p (Kv*(R.strength i)^(-a)))
  localError : ∀ (i : Fin J), i.val < m₀ → ∀ x,
    (∀ S, MemLp (fun q => X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
      (ENNReal.ofReal (2*p)) (R.law X J)) ∧
    (∑ S, eLpNorm (fun q => X.pinResidual R.lift R.order R.grid R.strength R.beta i q S x)
      (ENNReal.ofReal (2*p)) (R.law X J)) ≤ ENNReal.ofReal (Kl*(R.strength i)^(-a))
  productError : ∀ (i : Fin J) (l : ℕ) (hil : i.val < l), l ≤ m₀ →
    ∀ a' : LiftLabel (X.Grp l) n,
      let v := fun z : X.LocHistory J n =>
        X.liftHistoryProduct R.lift (i.val+1) (l-(i.val+1)) z *ᵥ
          cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
            (show l = i.val+1+(l-(i.val+1)) by omega)) (Pi.single a' 1)
      MemLp (X.liftHistoryError R.lift R.grid R.strength R.beta i v)
        (ENNReal.ofReal (2*p)) (R.law X J) ∧
      eLpNorm (X.liftHistoryError R.lift R.grid R.strength R.beta i v)
        (ENNReal.ofReal (2*p)) (R.law X J) ≤ ENNReal.ofReal (Ks*(B i)^(-a))

theorem all_history_result {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    (B : ℕ → ℝ) (m₀ j : ℕ) (p M a M₀ Cr Cp C₂ Cg C₂g Kl Kv Ks Ce : ℝ)
    (hL : 2 ≤ L) (ht : 3 ≤ t 0) (hw : 3 ≤ w 0) (hmj : m₀ ≤ j)
    (hp : 2 ≤ p) (hM : 0 < M) (hM₀ : 0 < M₀) (hC₂ : 1 ≤ C₂) (hCg : 0 < Cg)
    (hC₂g : 0 < C₂g) (hC₂g' : C₂g ≤ C₂) (ha : M+C₂+3 < a)
    (hKl : 0 ≤ Kl) (hKv : 0 ≤ Kv) (hKs : 0 ≤ Ks)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hH₀ : 0 ≤ H₀)
    (hCp : max Cg (23*7*2^13*(Fintype.card (RotPlane n):ℝ)*Cg) ≤ Cp)
    (hCe : 23*(Fintype.card (RotPlane n):ℝ)*((Kl+Kv)*C₂*2^a+
      ((Fintype.card (RotPlane n):ℝ)+1)*(1+2*H₀/(1-ρ))*
      (49*(Fintype.card (RotPlane n):ℝ)*Ks*C₂)/(stiffGamma n L)) ≤ Ce)
    (H : HistoryInputs (J := J) R (rectChain t w) B m₀ φ ρ H₀ p a M₀ Cg C₂g Kl Kv Ks)
    (hradii : ∀ k ≤ m₀, ∃ r : ℕ → ℝ, 0 ≤ r k ∧
      (∀ i < k, r (i+1) + (L:ℝ)^i * (Real.log (R.strength i)^22 + L + 2) ≤ r i) ∧
      ∀ i ≤ k, r i ≤ Cr*(L:ℝ)^k*(1+Real.log (B k))^30)
    (hmar : ∀ k ≤ m₀, Cr*(L:ℝ)^k*(1+Real.log (B k))^30 ≤ (L:ℝ)^j) :
    ∀ (k : Fin (J+1)), k.val ≤ m₀ → ∀ S A, PinStart (rectChain t w) k S A →
      (∀ (i : Fin J), i.val < k.val → (rectChain t w).IsLocFuture i.val
        (R.error (rectChain t w) k A i)) ∧
      PinRangeAt R (rectChain t w) B k A S Cr ∧ PinFibreReady R k A ∧
      (PinInSquare (rectChain t w) R k j S →
        PinCountReady R (rectChain t w) B k A p M Cp Ce Cp j) := by
  intro k hk S A hA
  have hK := H.kernel k hk
  have hB (i : ℕ) (hi : i ≤ k.val) : 1 < B i := by linarith [H.B_large i (hi.trans hk)]
  have hG₂ := growth_mono A B (2*p) C₂g C₂ hC₂g hC₂g'
      (fun i hi => (hB i hi).le) (fun i hi => H.anti i k hi hk) (H.growth2 k hk S A hA)
  have hRange := radius_of_scales hK hL A hA B Cr (hradii k hk)
  have hlog (i : ℕ) (hi : i < k.val) :
      Real.log (R.lift i).strength ≤ 2*(1+Real.log (B i)) := by
    rw [hK.match_strength i hi]
    linarith [(log_comparison hM₀.le (H.B_large i (hi.le.trans hk))
      (H.remaining i (hi.le.trans hk)).2).2.2.2.2.2.2]
  have hcomp (i : ℕ) (hi : i < k.val) : B i/2 ≤ R.strength i := by
    linarith [(abs_le.mp (H.remaining i (hi.le.trans hk)).2).1,H.B_large i (hi.le.trans hk)]
  refine history_result hK A hA ht hw hL hρ hρ' hH₀ B j (hk.trans hmj)
    p M a Cr Cp C₂ Cg Kl Kv Ks Ce hp hM hC₂ hCg ha hKl hKv hKs hCp hCe hB
    (fun i l hil hl => H.anti i l hil (hl.trans hk))
    (fun i hi => (H.remaining i (hi.trans hk)).1) hcomp
    (fun i hi => H.positive i (by have := k.isLt; omega)) hlog
    (fun i hi => by rw [hK.match_strength i hi]; exact H.log26 i (hi.le.trans hk))
    hRange (hmar k hk) (H.growth k hk S A hA) hG₂
    (fun i hi => H.vertical i (hi.trans_le hk)) (fun i hi => H.localError i (hi.trans_le hk)) ?_
  intro i l hil hl a'
  exact score_from_product i l hil a' (2*p) (Ks*(B i)^(-a))
    (H.productError i l hil (hl.le.trans hk) a').2

end SigmaModel.PinInputs
