module

public import SigmaModel.Proofs.Point.Return.Field
public import SigmaModel.Proofs.Point.Return.Rotation
public import SigmaModel.Proofs.Point.Return.Geometry

/-! # Return estimate at a fixed history and comparison square, L7522–L7594. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.PointReturn

open FormCalc CostLiftOne Bg Classical

variable {n L J i : ℕ} {t : ℕ → ℕ} [∀ k, NeZero (t k)]
local notation "X" => rectChain t t
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) J n
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config (Site (t 0) (t 0)) n

/-- All active input coefficients, and hence their whole cells, lie inside the chosen collar. -/
theorem rotation_collar {φ : ℝ → ℝ} (hL : 0 < L)
    (hc : (X).IsCompatible (fun _ => ordinaryGrid φ L) J) (hi : i ≤ J)
    (U : Ξ → (X).Grp i → Amb n) (u : (X).Grp i → ℝ) (b : ℕ → ℝ)
    (hu : ∀ h y, ‖U h y‖ ≤ u y) (hdiv : 4 ∣ L^J)
    (hs : ∀ y, u y ≠ 0 → ∃ z ∈ pointMiddle (0 : G) (L^J), siteMaxDist
      ((X).per 0 |>.proj ((L^i : ℤ) • ((X).per i).lift y)) z ≤
        11 * L^i * spinRadius 1 (b i))
    (w : ℕ)
    (hroom : (w : ℝ) + 22 * (L : ℝ)^i * spinRadius 1 (b i) + 2*(L:ℝ)^i ≤ (L:ℝ)^J / 4) :
    ∀ a h, rotation hi U h a ≠ 0 → ∀ x : G, owner (φ := φ) (L := L) i x = a.1 →
      x ∈ square ((w : ZMod (t 0)), (w : ZMod (t 0))) (L^J-2*w) := by
  intro a q ha x hx
  have hne : u a.1 ≠ 0 := by
    intro hz
    apply ha
    exact norm_le_zero_iff.mp (((rotation_bound hi U q a).trans (hu q a.1)).trans_eq hz)
  apply descendant_collar hL hc hi hdiv a.1 x hx (hs _ hne)
  push_cast
  linarith

/-- Convert the absolute-level collar into the depth-indexed support condition. -/
theorem input_support {φ : ℝ → ℝ} (A : Ξ → LiftLabel ((X).Grp i) n → ℝ)
    (w : ℕ) (hA : ∀ a h, A h a ≠ 0 → ∀ x : G, owner (φ := φ) (L := L) i x = a.1 →
      x ∈ square ((w : ZMod (t 0)), (w : ZMod (t 0))) (L^J-2*w)) :
    ∀ a h, inputArray A h a ≠ 0 →
      (X).liftResamplingSites (fun _ => ordinaryGrid φ L) i {a.1} ⊆
        square ((w : ZMod (t 0)), (w : ZMod (t 0))) (L^J-2*w) := by
  intro a h ha x hx
  simp only [TorusChain.liftResamplingSites, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton] at hx
  unfold inputArray at ha
  apply hA (cast (congrArg (fun z => LiftLabel ((X).Grp z) n) (Nat.zero_add i)) a)
    h ha x
  unfold owner
  rw [hx]
  have he (j k : ℕ) (e : j = k) (a : LiftLabel ((X).Grp j) n) :
      (cast (congrArg (fun z => LiftLabel ((X).Grp z) n) e) a).1 =
        cast (congrArg (X).Grp e) a.1 := by
    subst k
    rfl
  exact (he _ _ (Nat.zero_add i) _).symm

/-- Uniform scalar bound for the sum of the projected norm and the error norm. -/
theorem combine_output {β B d Cproj Kerr Csum M : ℝ} {n L i : ℕ}
    (hβ : 0 < β) (hB : 0 < B) (hd : 0 < d)
    (hCproj : 0 ≤ Cproj) (hKerr : 0 ≤ Kerr) (hCsum : 0 ≤ Csum)
    (U₁ U₂ : ℝ) (hU₁ : 0 ≤ U₁) (hU₂ : 0 ≤ U₂) :
    β.sqrt/d * (Cproj * (L:ℝ)^i * (B/β).sqrt *
        (Fintype.card (RotPlane n) : ℝ).sqrt * U₂) +
        Kerr * (Fintype.card (RotPlane n) : ℝ) * Csum * B^(-M) * U₁ ≤
      (1+Cproj*(Fintype.card (RotPlane n) : ℝ).sqrt+
          Kerr*(Fintype.card (RotPlane n) : ℝ)*Csum) *
        ((L:ℝ)^i * B.sqrt/d * U₂+B^(-M)*U₁) := by
  have hβs : 0 < β.sqrt := Real.sqrt_pos.2 hβ
  rw [Real.sqrt_div hB.le]
  have he : β.sqrt/d * (Cproj * (L:ℝ)^i * (B.sqrt/β.sqrt) *
        (Fintype.card (RotPlane n) : ℝ).sqrt * U₂) =
      Cproj*(Fintype.card (RotPlane n) : ℝ).sqrt * ((L:ℝ)^i * B.sqrt/d * U₂) := by
    field_simp
  rw [he]
  have h1 : 0 ≤ (L:ℝ)^i * B.sqrt/d * U₂ := by positivity
  have h2 : 0 ≤ B^(-M)*U₁ := by positivity
  have h3 : 0 ≤ Cproj*(Fintype.card (RotPlane n) : ℝ).sqrt := by positivity
  have h4 : 0 ≤ Kerr*(Fintype.card (RotPlane n) : ℝ)*Csum := by positivity
  calc
    _ = Cproj*(Fintype.card (RotPlane n) : ℝ).sqrt * ((L:ℝ)^i * B.sqrt/d * U₂) +
        (Kerr*(Fintype.card (RotPlane n) : ℝ)*Csum)*(B^(-M)*U₁) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg h3 h2, mul_nonneg h4 h1]

end SigmaModel.PointReturn
