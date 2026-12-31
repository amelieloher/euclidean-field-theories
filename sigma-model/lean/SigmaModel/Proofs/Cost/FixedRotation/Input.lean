module

public import SigmaModel.Proofs.Cost.FixedRotation.Local

/-! Relate the literal stopping-level indices to the absolute-level arrays,
and retain the spatial moment of L4924. -/

public section

open MeasureTheory
open scoped ENNReal Matrix
namespace SigmaModel.CostFixedRotation

open FormCalc CostLiftOne CostPathLength

variable {n J L : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)] {φ : ℝ → ℝ}
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "g" => fun _ => ordinaryGrid φ L

omit [NeZero L] in
theorem input_data {k k' : ℕ} (he : k' = k) (hk : k ≤ J)
    (F : LiftLabel ((X).Grp k') n → Ξ → ℝ)
    (hF : ∀ α, (X).IsLocFuture k (F α))
    (hSmooth : ∃ G' : (∀ i : Fin (J+1), (X).Grp i → Amb n) → LiftLabel ((X).Grp k') n → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G' ∧
      ∀ ω α, G' (fun i => Bg.ambientConfig (ω i)) α = F α ω)
    (S : Finset G) (M : ℝ)
    (hS : ∀ α ω, F α ω ≠ 0 → ∀ x : G,
      cast (congrArg (X).Grp ((Nat.zero_add k).trans he.symm)) ((X).liftAncestor g 0 k x) =
        α.1 → x ∈ S)
    (hsize : ∀ x ω, Real.sqrt (∑ τ : Bg.RotPlane n, F (x,τ) ω^2) ≤ M)
    (hfix : ∀ x ω, liftGenerator (fun α => F α ω) x (ω ⟨k',by omega⟩ x) = 0) :
    ∃ A : FutureArray X n J k,
      (∀ (ω : Ξ) (α : LiftLabel ((X).Grp k') n),
        A.coeff ω (cast (congrArg (X).Grp he) α.1,α.2) = F α ω) ∧
      (X).pinDescendants g k A.sites ⊆ (S : Set G) ∧
      (∀ ω x, ‖liftAtSite (A.coeff ω) x‖ ≤ M) ∧
      (∀ ω x, liftGenerator (A.coeff ω) x (ω ⟨k,by omega⟩ x) = 0) := by
  subst k'
  obtain ⟨G',hG',hEq⟩ := hSmooth
  obtain ⟨A,hA⟩ := FutureArray.of_ambient F hF G' hG' hEq
  refine ⟨A,?_,?_,?_,?_⟩
  · intro ω α
    rw [hA]
    rfl
  · intro x hx
    change owner (φ := φ) (L := L) k x ∈ A.sites at hx
    obtain ⟨ω,τ,hω⟩ := hx
    rw [hA] at hω
    exact hS _ _ hω x rfl
  · intro ω x
    rw [size_eq,hA]
    exact hsize x ω
  · intro ω x
    rw [hA]
    exact hfix x ω

omit [NeZero L] in
theorem input_copy {k : ℕ} (b : ℕ → ℝ) (F : LiftLabel ((X).Grp (0+k)) n → Ξ → ℝ)
    (A : FutureArray X n J k)
    (he : ∀ (ω : Ξ) (α : LiftLabel ((X).Grp (0+k)) n),
      A.coeff ω (cast (congrArg (X).Grp (Nat.zero_add k)) α.1,α.2) = F α ω) :
    copyHat g b k (fun a ω => A.coeff ω a) =
      fun η I => (X).liftHat g b (fun ω => costOneAction ((X).liftCopy g 0 k)
        (fun α => F α ω) (ω 0) I) η := by
  rw [copyHat_eq]
  simp_rw [he]

omit [NeZero L] in
theorem input_moment {k : ℕ} (μ : Measure Ξ) (Q : Finset G) (q : ℝ)
    (F : LiftLabel ((X).Grp (0+k)) n → Ξ → ℝ) (A : FutureArray X n J k)
    (he : ∀ (ω : Ξ) (α : LiftLabel ((X).Grp (0+k)) n),
      A.coeff ω (cast (congrArg (X).Grp (Nat.zero_add k)) α.1,α.2) = F α ω) :
    costSpatialMoment μ (2*q) Q (fun x ω => ‖liftAtSite (A.coeff ω)
      (owner (φ := φ) (L := L) k x)‖) =
      ((Q.card : ℝ≥0∞)⁻¹ * ∑ x ∈ Q, ∫⁻ ω,
        ENNReal.ofReal (Real.sqrt (∑ τ : Bg.RotPlane n,
          F ((X).liftAncestor g 0 k x,τ) ω ^ 2) ^ (2*q)) ∂μ) ^ (2*q)⁻¹ := by
  unfold costSpatialMoment
  congr 2
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  funext ω
  rw [abs_of_nonneg (norm_nonneg _), size_eq]
  congr 3
  apply Finset.sum_congr rfl
  intro τ _
  exact congrArg (fun y : ℝ => y^2) (he ω ((X).liftAncestor g 0 k x,τ))

theorem finish_input (hL : 2 ≤ L) (hc : (X).IsCompatible g J)
    (D : ℕ → LiftStepData n L) (b B Ag : ℕ → ℝ) (β r m q Cv Ch : ℝ)
    (j k : ℕ) (a : G) (w₀ v : ℕ) (w : ℕ → ℕ)
    (bounds : CostBounds (t := t) (φ := φ) (J := J) D b B β r m q Cv Ch j k a v w)
    (ρ H R Z K Cp Sv Sh : ℝ) (P : ∀ i, (X).Grp i → (X).Grp (i+1) → ℝ)
    (z : ∀ i, (X).Grp i → Ξ → ℝ) (data : StepData (φ := φ) D b B β q ρ H R Z K Cp k P z)
    (hn : 3 ≤ n) (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hβ : 0 < β) (hm : 1 < m) (hq : 2 ≤ q) (hCv : 0 ≤ Cv) (hCh : 0 ≤ Ch)
    (hH : 0 < H) (hR : 0 < R) (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hCp : 0 ≤ Cp)
    (hSv : 0 ≤ Sv) (hSh : 0 ≤ Sh) (hk : k ≤ J) (hB : ∀ i ≤ k, 1 ≤ B i)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (F : FutureArray X n J k)
    (hfix : ∀ ω x, liftGenerator (F.coeff ω) x (ω ⟨k,by omega⟩ x) = 0)
    (hF : ∀ ω x, ‖liftAtSite (F.coeff ω) x‖ ≤ B k)
    (hS : (X).pinDescendants g k F.sites ⊆
      (square (a+((w₀ : ZMod (t 0)),(w₀ : ZMod (t 0)))) (L^j-2*w₀) : Set G))
    (hRoom : ∀ l ≤ k, (L : ℝ)^l * (L+Real.log (b l)^18) + v ≤ w₀ ∧
      (L : ℝ)^l * (L+Real.log (b l)^18) + w l ≤ w₀)
    (hQcard : (square a (L^j)).card = (L^j)^2)
    (hSumV : B k * (∑ l ∈ Finset.range (k+1), Real.sqrt (B l/B k) *
      B l^(-7 : ℝ)) ≤ Sv * B k^(-5 : ℝ))
    (hSumH : (∑ l ∈ Finset.range k, (L : ℝ)^l * Real.sqrt (B l/B k) *
      (1+(k-l : ℕ)) * (L : ℝ)^((k-l : ℕ)/(2 : ℝ))) ≤ Sh*(L : ℝ)^k) :
    let A := costSpatialMoment ((X).locHistoryLaw g b β J) (2*q) (square a (L^j))
      (fun x ω => ‖liftAtSite (F.coeff ω) (owner (φ := φ) (L := L) k x)‖)
    slowNorm β r (square a (L^j)) (2*m) (copyHat g b k (fun a ω => F.coeff ω a))
      (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (max ((max 1 (2*H)*Cv)*Sv)
        ((Ch * Real.sqrt (Fintype.card (Bg.RotPlane n)) *
          (Cp + K * (Real.sqrt 2 * L * R) * Z * Real.sqrt 32))*Sh) *
          (L : ℝ)^j * Real.sqrt (B k/β)) *
        (ENNReal.ofReal (B k^(-1/2 : ℝ)) * A + ENNReal.ofReal (B k^(-5 : ℝ))) := by
  intro A
  let Q := square a (L^j)
  have hTopV : (X).pinDescendants g k F.sites ⊆
      (square (a+((v : ZMod (t 0)),(v : ZMod (t 0)))) (L^j-2*v) : Set G) := by
    intro x hx
    have hz : ((X).per 0).dist x x = 0 := le_antisymm
      ((ObsTorus.dist_le _ (z := 0) (by simp)).trans_eq (by simp [euclNorm]))
      (ObsEnergy.dist_nonneg _ _ _)
    apply CostLiftOne.square_collar a x x (hS hx)
    change ((X).per 0).dist x x + v ≤ w₀
    rw [hz,zero_add]
    have h := (hRoom k le_rfl).1
    have hnon : 0 ≤ (L : ℝ)^k * (L+Real.log (b k)^18) :=
      mul_nonneg (by positivity) (add_nonneg (by positivity) (by positivity))
    linarith
  have hTopQ : (X).pinDescendants g k F.sites ⊆ (Q : Set _) := by
    intro x hx
    have hz : ((X).per 0).dist x x ≤ 0 :=
      (ObsTorus.dist_le _ (z := 0) (by simp)).trans_eq (by simp [euclNorm])
    have hroom : ((X).per 0).dist x x + (0 : ℕ) ≤ w₀ := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) w₀]
    have he : ((0 : ZMod (t 0)),(0 : ZMod (t 0))) = (0 : G) := rfl
    simpa [Q,he] using CostLiftOne.square_collar a x x (v := 0) (hS hx) hroom
  have hDefV l (hl : l < k) := defect_collar (φ := φ) (by omega) hc hl hk D F
    (data.smooth l hl) (Real.log (b l)^18) (by positivity) (data.range l hl)
    a (L^j) w₀ v hS (hRoom l hl.le).1
  have hDefH l (hl : l < k) := defect_collar (φ := φ) (by omega) hc hl hk D F
    (data.smooth l hl) (Real.log (b l)^18) (by positivity) (data.range l hl)
    a (L^j) w₀ (w l) hS (hRoom l hl.le).2
  have hQ : Q.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (square a (L^j)).card
    rw [hQcard]
    positivity
  let μ := (X).locHistoryLaw (n := n) g b β J
  have ⟨hAm,hMixed⟩ := spatial_mixed (by omega) hc hk F μ q hq Q hQ hTopQ
  change A ≠ ∞ at hAm
  have hM : Bg.MixedNorm.squareNorm μ (2*q) (fun x ω => liftAtSite (F.coeff ω) x) ≤
      (L : ℝ)^j/(L : ℝ)^k * A.toReal := by
    have hcard : Real.sqrt (Q.card : ℝ) = (L : ℝ)^j := by
      change Real.sqrt ((square a (L^j)).card : ℝ) = _
      rw [hQcard,Nat.cast_pow,Nat.cast_pow,Real.sqrt_sq (by positivity)]
    simpa only [hcard] using hMixed
  exact core_bound hL hc D b B Ag β r m q Cv Ch j k a v w bounds
    ρ H R Z K Cp Sv Sh P z data hn hreg hβ hm hq hCv hCh
    hH hR hZ hK hCp hSv hSh hk hB F hfix hF hTopV hDefV hDefH A hAm hM hSumV hSumH

end SigmaModel.CostFixedRotation
