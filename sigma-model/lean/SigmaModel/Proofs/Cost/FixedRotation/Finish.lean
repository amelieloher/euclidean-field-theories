module

public import SigmaModel.Proofs.Cost.FixedRotation.Input
public import SigmaModel.Proofs.Cost.FixedRotation.Labels

/-! Specialization of the fixed-rotation telescope to the paper's literal array,
L4921–L4988. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.CostFixedRotation

open FormCalc CostCopied CostLiftOne

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "g" => fun _ => ordinaryGrid φ L

theorem cost_bounds_at (grid : ℕ → StepGrid) (hg : grid = g)
    (hDual : NormDual.Stmt) (U : ℕ → LiftStepData n L) (b B Ag : ℕ → ℝ)
    (β r m q Ccop Cv Csupp : ℝ) (j k : ℕ) (hk : k ≤ J) (a : G) (v : ℕ)
    (hn : 3 ≤ n) (hβ : 0 < β) (hr : 0 < r) (hm : 1 < m) (hCv : 0 ≤ Cv)
    (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hsmooth : ∀ i < k, LiftSmoothKernel ((U i).kernel X i))
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (hBound : ∀ (l : Fin (J+1)), l.val ≤ k → ∀ (S : Set ((X).Grp l))
      (F : Ξ → LiftLabel ((X).Grp l) n → ℝ), PinStart X l S F →
      (X).pinDescendants grid l S ⊆
        (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G) →
      slowNorm β r (square a (L^j)) (2*m) ((X).pinHatOne U grid b l F)
        (torusLaw β (t 0) (t 0) n) ≤
          ENNReal.ofReal (Ccop*(L : ℝ)^j*Real.sqrt (B l/β)*B l^(-7 : ℝ)))
    (hLabels : ∀ l < k, OneLabelsAt (J := J) (t := t) ⟨grid,b,β,U,0,1⟩
      B j l a r m q Cv Csupp) :
    CostBounds (φ := φ) (J := J) (t := t) U b B β r m q Ccop Cv j k a v
      (fun l => ⌈Csupp*(L : ℝ)^l*(1+Real.log (B l))^18⌉₊) := by
  subst grid
  constructor
  · intro l hl A hS hF
    have hlJ := hl.trans hk
    let l' : Fin (J+1) := ⟨l,Nat.lt_succ_of_le hlJ⟩
    have hpin : PinStart X l' A.sites A.coeff := by
      exact A.pinStart (i := l') A.sites A.vanish_off
        (fun ω x => ⟨(hF ω x).1,(hF ω x).2 hlJ⟩)
    exact hBound l' hl A.sites A.coeff hpin hS
  · intro l hl A hS
    exact label_slow hDual U b B Ag β r m q Cv Csupp j l (by omega) a hn hβ hr hm hCv
      hreg (fun i hi => hsmooth i (hi.trans hl)) (hLabels l hl) A hS

theorem finish_literal (grid : ℕ → StepGrid) (hg : grid = g)
    (hL : 2 ≤ L) (hc : (X).IsCompatible g J)
    (U : ℕ → LiftStepData n L) (b B Ag : ℕ → ℝ) (β r m q Ccop Cv : ℝ)
    (j k : ℕ) (a : G) (w v : ℕ) (w' : ℕ → ℕ)
    (bounds : CostBounds (φ := φ) (t := t) (J := J) U b B β r m q Ccop Cv j k a v w')
    (ρ H R Z K Cp Sv Sh : ℝ) (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ)
    (z : ∀ i, (X).Grp i → Ξ → ℝ) (data : StepData (φ := φ) U b B β q ρ H R Z K Cp k P z)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hβ : 0 < β) (hm : 1 < m) (hq : 2 ≤ q) (hCcop : 0 ≤ Ccop) (hCv : 0 ≤ Cv)
    (hH : 0 < H) (hR : 0 < R) (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hSv : 0 ≤ Sv) (hSh : 0 ≤ Sh) (hk : k ≤ J) (hB : ∀ i ≤ k, 1 ≤ B i)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (hRoom : ∀ l ≤ k, (L : ℝ)^l * (L+Real.log (b l)^18) + v ≤ w ∧
      (L : ℝ)^l * (L+Real.log (b l)^18) + w' l ≤ w)
    (hQcard : (square a (L^j)).card = (L^j)^2)
    (hSumV : B k * (∑ l ∈ Finset.range (k+1), Real.sqrt (B l/B k) *
      B l^(-7 : ℝ)) ≤ Sv * B k^(-5 : ℝ))
    (hSumH : (∑ l ∈ Finset.range k, (L : ℝ)^l * Real.sqrt (B l/B k) *
      (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ))) ≤ Sh*(L : ℝ)^k) :
    let Q := square a (L^j)
    let inside := square (a + ((w : ZMod (t 0)),(w : ZMod (t 0)))) (L^j-2*w)
    let μ := (X).locHistoryLaw (n := n) grid b β J
    let Λ := LiftLabel ((X).Grp (0+k)) n
    ∀ (F : Λ → Ξ → ℝ), (∀ α, (X).IsLocFuture k (F α)) →
      (∃ G' : (∀ i : Fin (J+1), (X).Grp i → Amb n) → (Λ → ℝ),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' ∧
        ∀ ω α, G' (fun i => Bg.ambientConfig (ω i)) α = F α ω) →
      (∀ α ω, F α ω ≠ 0 → (X).liftResamplingSites grid k {α.1} ⊆ inside) →
      let size := fun x ω => Real.sqrt (∑ τ : Bg.RotPlane n, F (x,τ) ω^2)
      (∀ x ω, size x ω ≤ B k) →
      let i : Fin (J+1) := ⟨0+k,by omega⟩
      (∀ x ω, liftGenerator (fun α => F α ω) x (ω i x) = 0) →
      let h := (X).liftCopy grid 0 k
      let Uhat := fun η I => (X).liftHat grid b
        (fun ω => costOneAction h (fun α => F α ω) (ω 0) I) η
      let Am := ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, ∫⁻ ω,
        ENNReal.ofReal (size ((X).liftAncestor grid 0 k x) ω ^ (2*q)) ∂μ) ^ (2*q)⁻¹
      slowNorm β r Q (2*m) Uhat (torusLaw β (t 0) (t 0) n) ≤
        ENNReal.ofReal (max (max 1 (2*H)*Ccop*Sv)
          ((Cv*Real.sqrt (Fintype.card (Bg.RotPlane n)) *
            (Cp + K*(Real.sqrt 2*L*R)*Z*Real.sqrt 32))*Sh) *
          (L : ℝ)^j*Real.sqrt (B k/β)) *
        (ENNReal.ofReal (B k^(-1/2 : ℝ))*Am + ENNReal.ofReal (B k^(-5 : ℝ))) := by
  subst grid
  intro Q inside μ Λ F hF hSmoothF hSupp size hsize i hfix h Uhat Am
  obtain ⟨F',hF',hS',hsize',hfix'⟩ :=
    input_data (φ := φ) (L := L) (Nat.zero_add k) hk F hF hSmoothF inside (B k)
      (fun α ω hne x hx => hSupp α ω hne (by
        simp only [TorusChain.liftResamplingSites,Finset.mem_filter,Finset.mem_univ,
          true_and,Finset.mem_singleton]
        simpa using hx))
      hsize hfix
  have hUeq : copyHat g b k (fun α ω => F'.coeff ω α) = Uhat :=
    input_copy b F F' hF'
  have hAeq : costSpatialMoment μ (2*q) Q (fun x ω =>
      ‖liftAtSite (F'.coeff ω) (owner (φ := φ) (L := L) k x)‖) = Am :=
    input_moment μ Q q F F' hF'
  have hFinal := finish_input hL hc U b B Ag β r m q Ccop Cv j k a w v w' bounds
    ρ H R Z K Cp Sv Sh P z data hn hreg hβ hm hq hCcop hCv hH hR hZ hK hCp hSv hSh
    hk hB F' hfix' hsize' hS' hRoom hQcard hSumV hSumH
  dsimp only at hFinal
  rw [hUeq,hAeq] at hFinal
  exact hFinal

end SigmaModel.CostFixedRotation
