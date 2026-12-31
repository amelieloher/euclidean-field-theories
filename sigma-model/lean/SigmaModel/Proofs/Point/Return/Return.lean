module

public import SigmaModel.Proofs.Point.Return.Finish
public import SigmaModel.Proofs.Point.Lifted.Closed.PointProjectLifted
public import SigmaModel.Proofs.Lift.ProductGradient.Family
public import SigmaModel.Proofs.Lift.ProductError.Closed.LiftProductError
public import SigmaModel.Statements.Cost.Trace

/-! # PointReturn, l.point.return (L7517–L7595). -/

public section

open MeasureTheory Classical
open scoped ENNReal Matrix

namespace SigmaModel.PointReturn

open Bg FormCalc CostLiftOne

private theorem four_dvd_pow {L J : ℕ} (hL : 4 ≤ L) (hdy : IsDyadic L) (hJ : 0 < J) :
    4 ∣ L^J := by
  have hdiv : 4 ∣ L := by
    obtain ⟨k, rfl⟩ := hdy
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at hL
    exact Nat.pow_dvd_pow 2 hk
  exact hdiv.trans (by simpa using Nat.pow_dvd_pow L hJ)

private theorem history_steps {n L J j : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ k, NeZero (t k)]
    {s : StepScales n} {K : StepRules} {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {σ : ℕ → ℕ → ℝ}
    {H P D A M₀ β Pper : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hH : 2 ≤ H) (hrules : LocRegularRules K φ L Ag A σ)
    (hreg : LiftRegularHistory (L := L) K H P D A M₀ β Pper s b B Y t t J j) :
    ∀ k < J, (K.grid k).IsRegular Ag ∧ 0 < b k := by
  intro k hk
  refine ⟨by rw [hrules.2.1]; exact hrules.1, ?_⟩
  exact zero_lt_one.trans_le (Tools.one_le_strength
    (by rw [congrArg StepScales.L hreg.1.1]; exact Tools.stiffGamma_nonneg (L := L) hn (by omega))
    (by rwa [congrArg StepScales.H hreg.1.1])
    (hreg.1.2.2.2 k (hk.le.trans hreg.2.1.le)).1)

end SigmaModel.PointReturn

namespace SigmaModel

open PointReturn Bg FormCalc CostLiftOne

private structure ReturnConstants where
  q : ℝ
  Cproj : ℝ
  Csupp : ℝ
  Ccol : ℝ
  Kerr : ℝ
  Csum : ℝ
  hq : 2 ≤ q
  hCproj : 0 < Cproj
  hKerr : 0 < Kerr
  hCsum : 0 < Csum

private noncomputable def ReturnConstants.total (C : ReturnConstants) (n : ℕ) : ℝ :=
  1+C.Cproj*(Fintype.card (RotPlane n) : ℝ).sqrt+
    C.Kerr*(Fintype.card (RotPlane n) : ℝ)*C.Csum

private def ColumnBudgets {X : TorusChain} {n L J : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b B : ℕ → ℝ)
    (β p M Kerr : ℝ) (j : ℕ) (ν : Measure (X.LocHistory J n)) : Prop :=
    ∀ (h : Fin J) (k : ℕ) (_ : h.val < k), k ≤ j →
      ∀ a : LiftLabel (X.Grp k) n,
      let v := fun z : X.LocHistory J n =>
        X.liftHistoryProduct D (h.val + 1) (k - (h.val + 1)) z *ᵥ
          cast (congrArg (fun l => LiftLabel (X.Grp l) n → ℝ)
            (show k = h.val + 1 + (k - (h.val + 1)) by omega)) (Pi.single a 1)
      let f := X.liftHistoryError D g b β h v
      MemLp f (ENNReal.ofReal p) ν ∧ eLpNorm f (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (Kerr * B h ^ (-(M+2)))

private theorem rectangle_budgets {n L J j : ℕ} [NeZero L] {t : ℕ → ℕ}
    [∀ k, NeZero (t k)] (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b B : ℕ → ℝ)
    (β p M Kerr : ℝ)
    (hcol : ∀ (h : Fin J) (k : ℕ) (_ : h.val < k), k ≤ j →
      ∀ a : LiftLabel ((rectChain t t).Grp k) n,
      let X := rectChain t t
      let ν := X.locHistoryLaw (n := n) g b β J
      let v := fun z : X.LocHistory J n =>
        X.liftHistoryProduct D (h.val + 1) (k - (h.val + 1)) z *ᵥ
          cast (congrArg (fun l => LiftLabel (X.Grp l) n → ℝ)
            (show k = h.val + 1 + (k - (h.val + 1)) by omega)) (Pi.single a 1)
      let f := X.liftHistoryError D g b β h v
      MemLp f (ENNReal.ofReal p) ν ∧ eLpNorm f (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (Kerr * B h ^ (-(M+2)))) :
    ColumnBudgets D g b B β p M Kerr j ((rectChain t t).locHistoryLaw (n := n) g b β J) := by
  unfold ColumnBudgets
  intro h k hk hj a
  have hraw := hcol h k hk hj a
  dsimp only at hraw ⊢
  have hft (l : ℕ) : (TorusChain.fintype (rectChain t t) l) =
      (inferInstance : Fintype (Site (t l) (t l))) := Subsingleton.elim _ _
  have hde (l : ℕ) :
      (fun a b : Site (t l) (t l) => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Site (t l) (t l))) := Subsingleton.elim _ _
  rw [hft (h.val+1+(k-(h.val+1))), hde k]
  exact hraw

private structure ReadyHistory {n L J i j : ℕ} [NeZero L] (t : ℕ → ℕ)
    [∀ k, NeZero (t k)] (φ : ℝ → ℝ) (g : ℕ → StepGrid) (Ag : ℕ → ℝ)
    (b B : ℕ → ℝ) (β p M : ℝ) (hi : i ≤ J) (C : ReturnConstants) where
  D : ℕ → LiftStepData n L
  regular : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k
  smooth : ∀ k < i, LiftSmoothKernel ((D k).kernel (rectChain t t) k)
  range : ∀ k < i, ∀ (z : (rectChain t t).LocHistory J n) a a',
    (rectChain t t).liftHistoryStep D z k a a' ≠ 0 →
      (rectChain t t).liftParentDist (ordinaryGrid φ L) k a.1 a'.1 ≤ Real.log (b k)^18
  beta_pos : 0 < β
  strength : ∀ k ≤ i, 1 ≤ B k
  sum : ∑ h : Fin i, B h ^ (-(M+2)) ≤ C.Csum * B i ^ (-M)
  geometry : (⌈max C.Csupp C.Ccol * (L:ℝ)^i * (1+Real.log (B i))^18⌉₊ : ℝ) +
      22 * (L:ℝ)^i * spinRadius 1 (b i) + 2*(L:ℝ)^i ≤ (L:ℝ)^J/4
  collar : ∑ k ∈ Finset.range i, (L:ℝ)^k * (L+Real.log (b k)^18) ≤
      C.Ccol * (L:ℝ)^i * (1+Real.log (B i))^18
  columns : ColumnBudgets D g b B β p M C.Kerr j
    ((rectChain t t).locHistoryLaw (n := n) g b β J)
  projection : ∀ A : (rectChain t t).LocHistory J n →
      LiftLabel ((rectChain t t).Grp (0+i)) n → ℝ, (rectChain t t).IsLocFuture i A →
      (∀ a, MemLp (fun h => A h a) (ENNReal.ofReal C.q)
        ((rectChain t t).locHistoryLaw g b β J)) →
      (let wp := ⌈C.Csupp*(L:ℝ)^i*(1+Real.log (B i))^18⌉₊
       ∀ a h, A h a ≠ 0 → (rectChain t t).liftResamplingSites g i {a.1} ⊆
          square ((wp : ZMod (t 0)), (wp : ZMod (t 0))) (L^J-2*wp)) →
      let W := fun η I => (rectChain t t).liftHat g b
        (fun h => costOneAction ((rectChain t t).liftHistoryProduct D 0 i h) (A h) (h 0) I) η
      Measurable W ∧ MemLp W 2 (torusLaw β (t 0) (t 0) n) ∧
        eLpNorm (pointProjectionNorm β (square (0 : Site (t 0) (t 0)) (L^J)) W)
          (ENNReal.ofReal p) (torusLaw β (t 0) (t 0) n) ≤
            FormCalc.slowNorm β ((L:ℝ)^j) (square (0 : Site (t 0) (t 0)) (L^J))
              p W (torusLaw β (t 0) (t 0) n) ∧
        FormCalc.slowNorm β ((L:ℝ)^j) (square (0 : Site (t 0) (t 0)) (L^J))
          p W (torusLaw β (t 0) (t 0) n) ≤ ENNReal.ofReal
            (C.Cproj * (L:ℝ)^i * (B i/β).sqrt *
              Bg.MixedNorm.squareNorm ((rectChain t t).locHistoryLaw g b β J) C.q
                (fun a h => A h a))

private theorem column_from_product {X : TorusChain} {n L J i : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β p : ℝ)
    (hi : i ≤ J) (h : Fin i) (a : LiftLabel (X.Grp i) n)
    (ν : Measure (X.LocHistory J n)) (bound : ℝ≥0∞)
    (hc : let v := fun z : X.LocHistory J n =>
        X.liftHistoryProduct D (h.val + 1) (i - (h.val + 1)) z *ᵥ
          cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
            (show i = h.val + 1 + (i - (h.val + 1)) by omega)) (Pi.single a 1)
      let f := X.liftHistoryError D g b β (⟨h.val, by omega⟩ : Fin J) v
      MemLp f (ENNReal.ofReal p) ν ∧ eLpNorm f (ENNReal.ofReal p) ν ≤ bound) :
    MemLp (columnScore D g b β hi h a) (ENNReal.ofReal p) ν ∧
      eLpNorm (columnScore D g b β hi h a) (ENNReal.ofReal p) ν ≤ bound := by
  unfold columnScore TorusChain.pointLiftedArray
  exact hc

private theorem prepare (hTrace : CostTraceFactorTwo.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ (φ : ℝ → ℝ) (Ag : ℕ → ℝ) (F : FormClass), IsBump φ →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), LocRegularRules K φ L Ag A σ →
    ∀ P Dlog H M₀ : ℝ, 0 < A → 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    ∀ p M : ℝ, 2 < p → 0 < M → ∃ (C : ReturnConstants) (P₀ : ℝ), 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ)
        (t : ℕ → ℕ) [∀ k, NeZero (t k)] (J j i : ℕ) (hij : i < j) (hjJ : j < J),
        (∀ k, IsForm F (κ k)) → SpinActionInput K s F κ σ A β b Y →
        IsFreeTower K.grid κ Cf →
        LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b B Y t t J j →
        LocMarginAt L s.N j J (t 0) (t 0) (B j) Pper → B₀ ≤ B J →
          Nonempty (ReadyHistory (n := n) (L := L) (j := j) t φ K.grid Ag b B β p M
            (show i ≤ J by omega) C) := by
  classical
  intro n hn φ Ag F hφ
  obtain ⟨Lf, hfamily⟩ := LiftFamilyExists.proof n hn φ Ag F hφ
  obtain ⟨Le, herror⟩ := LiftProductError.proof n hn φ Ag F hφ
  obtain ⟨Lp, _, hproj⟩ := PointProjectLifted.proof n hn φ Ag F hφ
  obtain ⟨Lt, _, htrace⟩ := hTrace n hn
  let Lmin := max 4 (max Lf (max Le (max Lp Lt)))
  refine ⟨Lmin, le_max_left _ _, ?_⟩
  intro L _ hLmin hdy K A σ hrules P Dlog H M₀ hA hP hH hM₀ p M hp hM
  have hL₄ : 4 ≤ L := (le_max_left _ _).trans hLmin
  have hL₂ : 2 ≤ L := by omega
  have hfL : Lf ≤ L := by dsimp [Lmin] at hLmin; omega
  have heL : Le ≤ L := by dsimp [Lmin] at hLmin; omega
  have hpL : Lp ≤ L := by dsimp [Lmin] at hLmin; omega
  have htL : Lt ≤ L := by dsimp [Lmin] at hLmin; omega
  obtain ⟨c, C, hc, hcC, hfamily⟩ := hfamily L hL₂ hfL hdy K A σ hA hrules
  obtain ⟨d, hfamily⟩ := hfamily P Dlog H M₀ hP hH hM₀
  have hσ : ∀ r ∈ polyOrders, 0 < σ r.1 r.2 := fun r hr => (hrules.2.2.2.2.2 0 r hr).1
  obtain ⟨Ms, Jorder, qscore, hMs, hqscore, herror⟩ :=
    herror L hL₂ heL hdy K A σ d c C hrules hσ hc hcC P Dlog H M₀ hP hH hM₀
      p (M+2) (by linarith) (by linarith)
  obtain ⟨Cjet, Cscore, Pf, hCscore, hPf, hfamily⟩ := hfamily Ms hMs
  obtain ⟨Kerr, Pe, hKerr, hPe, herror⟩ := herror Jorder le_rfl Cjet
    (Cscore qscore) (hCscore qscore hqscore)
  obtain ⟨q, Cproj, Csupp, hq, hCproj, hCsupp, hproj⟩ :=
    hproj L hpL hdy K A σ hrules d c C hc hcC P Dlog H M₀ p hA hP hH hM₀ hp
  obtain ⟨Pp, hPp, hproj⟩ := hproj Jorder Cjet
  obtain ⟨Ccol, hCcol, hcollar⟩ := collar_scale n L hL₂ M₀ hM₀.le
  let Cs := max Csupp Ccol
  have hCs : 1 ≤ Cs := hCsupp.trans (le_max_left _ _)
  obtain ⟨Bg, hBg, hgeom⟩ := collar_room n L hL₂ M₀ Cs hM₀.le hCs
  obtain ⟨Bs, hBs, hsmooth⟩ := smooth_range_family hn hL₂ hrules hc hcC hH hM₀ Jorder Cjet
  obtain ⟨Ht, hHt, htrace⟩ := htrace L htL hdy
  obtain ⟨Bt, hBt, htrace⟩ := htrace Ht le_rfl p 1 (by linarith) le_rfl
  obtain ⟨Csum, hCsum, hsum⟩ := error_sum n L hn hL₂
  have hqi : 2 ≤ q := hp.le.trans hq
  let R : ReturnConstants := ⟨q, Cproj, Csupp, Ccol, Kerr, Csum, hqi, hCproj, hKerr, hCsum⟩
  let Pmin := max 31 (max Pf (max Pe Pp))
  refine ⟨R, Pmin, by dsimp [Pmin]; positivity, ?_⟩
  intro Pper hPper
  have hP31 : 31 ≤ Pper := (le_max_left _ _).trans hPper
  have hPf' : Pf ≤ Pper :=
    (le_max_left Pf _).trans ((le_max_right (31:ℝ) _).trans hPper)
  have hPe' : Pe ≤ Pper := by
    dsimp [Pmin] at hPper
    exact (le_max_left Pe Pp).trans ((le_max_right Pf _).trans ((le_max_right _ _).trans hPper))
  have hPp' : Pp ≤ Pper := by
    dsimp [Pmin] at hPper
    exact (le_max_right Pe Pp).trans ((le_max_right Pf _).trans ((le_max_right _ _).trans hPper))
  obtain ⟨Bf, hBf, hfamily⟩ := hfamily Pper hPf'
  obtain ⟨Be, hBe, herror⟩ := herror Pper hPe'
  obtain ⟨Bp, hBp, hproj⟩ := hproj Pper hPp'
  let Bmin := 2+Bf+Be+Bp+Bg+Bs+Ht+Bt
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro s β b B Y κ Cf t _ J j i hij hjJ hκ hinput hfree hreg hmar hB
  let X := rectChain t t
  have hbig : 2+Bf+Be+Bp+Bg+Bs+Ht+Bt ≤ B J := hB
  have S := scaleBounds hn hL₂ hH hreg.1 hmar.2.1 (by linarith : 1 ≤ B J)
  have hBj := S.monotone j J hjJ.le le_rfl
  have hBi := S.monotone i J (hij.le.trans hjJ.le) le_rfl
  have hrem k (hk : k ≤ J) := (hreg.1.2.2.2 k (hk.trans hmar.2.1)).2.1
  have hr := history_steps hn hL₂ hH hrules hreg
  have hc' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hrules.2.1]
    exact hreg.2.1.compatible
  have ht : 3 ≤ t 0 := hreg.2.2.1
  have hβ : 0 < β := S.beta_pos
  obtain ⟨hβt, hJt⟩ := grid_of_remaining hn hL₂ hHt (by linarith : Ht ≤ B J)
    (hrem J le_rfl)
  have hpast : IsCostPast n L β 1 p B J := fun k hk =>
    htrace β hβt J hJt B hrem (by linarith) k (by omega)
  obtain ⟨Remainder, hfamily⟩ := hfamily s β b B Y κ Cf j hκ hfree hinput hreg.1
    (hjJ.le.trans hmar.2.1) (by linarith)
  let D : ℕ → LiftStepData n L :=
    fun k => ⟨K, k, b k, b (k+1), κ k, Cf k, Remainder k, C, Jorder⟩
  have hD : LiftProductFamily D K φ Ag F σ A d c C Jorder j Cjet b κ Cf :=
    (hfamily Jorder).1
  have hscore := (hfamily Jorder).2 J t t hreg qscore hqscore
  have hs := hsmooth hP31 (by linarith : Bs ≤ B J) hreg hmar D hD
  have hsm k (hk : k < i) := (hs k (hk.trans hij)).1
  have hcol := herror s β b B Y κ Cf J j t t hκ hinput.2.1 hfree hreg
    (by linarith : Be ≤ B j) D hD hscore
  have hker (k : ℕ) (hk : k < i) (st : X.LocHistory J n) a a' :
      X.liftHistoryStep D st k a a' ≠ 0 →
        X.liftParentDist (ordinaryGrid φ L) k a.1 a'.1 ≤ Real.log (b k)^18 := by
    rw [TorusChain.liftHistoryStep, dite_eq_left (show k < J by omega)]
    exact (hs k (hk.trans hij)).2 a a' _ _
  have hiJ : i ≤ J := by omega
  have hgeom' := hgeom j J β b B S hjJ (by linarith : Bg ≤ B J) Pper hP31
    hmar.2.2.2.2 i hij.le
  have hcollar' : ∑ k ∈ Finset.range i, (L:ℝ)^k * (L+Real.log (b k)^18) ≤
      Ccol * (L:ℝ)^i * (1+Real.log (B i))^18 := by
    have h := hcollar J β b B S 0 i (Nat.zero_le _) hiJ
    rw [Nat.Ico_zero_eq_range] at h
    linarith
  have hsum' := hsum β i B (S.strength i hiJ) (fun k hk => hrem k (hk.trans hiJ)) M hM.le
  refine ⟨⟨D, hr, hsm, hker, hβ, (fun k hk => S.strength k (hk.trans hiJ)),
    hsum', hgeom', hcollar', ?_, ?_⟩⟩
  · exact @rectangle_budgets n L J j _ t _ D K.grid b B β p M Kerr hcol
  · intro G hG hGm hGs
    exact hproj s β b B Y κ Cf J t hκ hinput.2.1 hfree hβ i j J hij.le
      (by linarith : Bp ≤ B J) hreg hmar hpast D hD 0 G hG hGm
      (by simpa only [zero_add] using hGs)

private theorem column_bound_generic {X : TorusChain} {n L J i j : ℕ} [NeZero L]
    (D : ℕ → LiftStepData n L) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β p M Kerr : ℝ)
    (B : ℕ → ℝ) (hi : i ≤ J) (hij : i ≤ j) (ν : Measure (X.LocHistory J n))
    (hcol : ColumnBudgets D g b B β p M Kerr j ν) :
    ∀ (h : Fin i) (a : LiftLabel (X.Grp i) n),
    MemLp (columnScore D g b β hi h a) (ENNReal.ofReal p) ν ∧
      eLpNorm (columnScore D g b β hi h a) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (Kerr * B h ^ (-(M+2))) := by
  intro h a
  unfold ColumnBudgets at hcol
  exact column_from_product D g b β p hi h a ν _ (hcol ⟨h.val, by omega⟩ i h.isLt hij a)

theorem PointReturn.proof_of (hTrace : CostTraceFactorTwo.Stmt) : PointReturn.Stmt := by
  intro n hn φ Ag F hφ
  obtain ⟨Lmin, hLmin, h⟩ := prepare hTrace n hn φ Ag F hφ
  refine ⟨Lmin, hLmin, ?_⟩
  intro L _ hL hdy K A σ hrules P Dlog H M₀ hA hP hH hM₀ p M hp hM
  obtain ⟨C, P₀, hP₀, h⟩ := h L hL hdy K A σ hrules P Dlog H M₀ hA hP hH hM₀ p M hp hM
  refine ⟨C.total n, P₀, ?_, hP₀, ?_⟩
  · unfold ReturnConstants.total
    have := C.hCproj
    have := C.hKerr
    have := C.hCsum
    positivity
  intro Pper hPper
  obtain ⟨B₀, hB₀, h⟩ := h Pper hPper
  refine ⟨B₀, hB₀, ?_⟩
  intro s β b B Y κ Cf t _ J j i hij hjJ hκ hinput hfree hreg hmar hB
  obtain ⟨R⟩ := h s β b B Y κ Cf t J j i hij hjJ hκ hinput hfree hreg hmar hB
  intro X ν μ Q Qmid U f u hU hf hfL hu huSupp hw dtime hdtime V
  have hL₄ : 4 ≤ L := hLmin.trans hL
  have hL₂ : 2 ≤ L := by omega
  refine @finish_case n L J i _ t _ hn hreg.2.2.1 hL₂ φ β p M C.q
    R.beta_pos hp C.hq K.grid Ag b B (by omega) hrules.2.1 hreg.2.1.compatible
    R.regular R.D R.smooth R.range U f u hU hf hfL hu
    (four_dvd_pow hL₄ hdy (by omega)) huSupp hw C.Cproj C.Csupp C.Ccol C.Kerr C.Csum
    C.hCproj C.hKerr C.hCsum R.strength R.sum R.geometry R.collar ?_ ?_ dtime hdtime
  · exact @column_bound_generic (rectChain t t) n L J i j _ R.D K.grid b β p M C.Kerr
      B (by omega) hij.le ((rectChain t t).locHistoryLaw (n := n) K.grid b β J) R.columns
  · intro G hG hGm hGs
    have hh := R.projection G hG hGm hGs
    exact ⟨hh.1, hh.2.1, hh.2.2.1.trans hh.2.2.2⟩

end SigmaModel
