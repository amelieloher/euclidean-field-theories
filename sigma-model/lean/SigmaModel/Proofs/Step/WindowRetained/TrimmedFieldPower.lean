module

public import SigmaModel.Proofs.Step.WindowRetained.FieldPower
public import SigmaModel.Proofs.Step.WindowRetained.TrimmedSample
public import SigmaModel.Proofs.Step.WindowRetained.LocalPhysicalBudget
public import SigmaModel.Proofs.Step.WindowRetained.AreaPath

/-! On the active chart the trimmed physical field, its affine residual and
all local energy contributions inherit common polynomial parameter jets,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn 𝕜 n G G') (B P : Finset G') (V : D → Config G' n)
  (a : D) (Z : X.free B ∅ × Fin n → ℝ) (T : ℝ)

local notation "qt" => (fun t => trimmedSample X B P (V t) Z)

/-- A single record for all the physical fields needed by the local, matrix
and polynomial exponent jets. -/
structure TrimmedFieldBudget : Prop where
  spin : ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (qt t x : Amb n)) a (T ^ 600)
  tangent : ∀ x ∈ X.free B ∅, LiftFlatScore.JetAt 8
    (fun t => X.coord (V t) (qt t) x) a (T ^ 1802)
  mean : ∀ x : G, LiftFlatScore.JetAt 8
    (fun t => X.mu ⟨B,∅,V t,qt t⟩ x) a (T ^ 35)
  localInputs : LocalPhysicalInputs X B V qt a T (T ^ 10207)

/-- Polynomial jets for the active trimmed sample. All exponents in the
bounds are numerical constants independent of the lattice and region. -/
theorem trimmed_field_power (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X : StepOn 𝕜 n G G') (B P : Finset G') {Ag : ℕ → ℝ}
      (_hg : X.g.IsRegular Ag) (_hc : X.T.IsCoarse X.g X.T')
      (V : D → Config G' n) (a : D) (Z : X.free B ∅ × Fin n → ℝ) (T : ℝ),
      FinitePathScale X B T → C ≤ T → FieldPathBudget X B V a Z T →
      (∀ y ∈ B, LiftFlatScore.JetAt 8 (fun t => (V t y : Amb n)) a T) →
      (∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
        ‖sampleCoord X B (V a) Z x‖ ≤ 1 / 3) →
      TrimmedFieldBudget X B P V a Z T := by
  obtain ⟨Ce,hCe,henergy⟩ := uniform_energy_power
  obtain ⟨Ca,hCa,harea⟩ := area_path_jet
  obtain ⟨Cq,hCq,hspin⟩ := trimmed_sample_path_jet n
  let C := max (max Ce Ca) Cq
  refine ⟨C,hCq.trans (le_max_right _ _),?_⟩
  intro 𝕜 G G' D _ _ _ _ _ X B P Ag hg hc V a Z T hs hC hfield hV hsmall
  have hT₀ : 0 ≤ T := by linarith [hs.large]
  have hT : 1 ≤ T := by linarith [hs.large]
  have hCeT : Ce ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hC)
  have hCaT : Ca ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hC)
  have hqt (x : G) := hspin X B P V Z a (T ^ 74) (one_le_pow₀ hT)
    (fun y hy => (hfield.parent y hy).mono (le_self_pow₀ hT (by norm_num)))
    (fun y hy => ⟨hsmall y hy,hfield.coord y⟩) x
  have hq : ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8
      (fun t => (trimmedSample X B P (V t) Z x : Amb n)) a (Cq * (T ^ 74) ^ 8) := hqt
  exact (by
    have hCqT : Cq ≤ T := (le_max_right _ _).trans hC
    have hspin' (x : G) (hx : x ∈ X.sites B) :
        LiftFlatScore.JetAt 8 (fun t => (trimmedSample X B P (V t) Z x : Amb n))
          a (T ^ 600) := by
      apply (hq x hx).mono
      calc
        _ ≤ T * (T ^ 74) ^ 8 := by gcongr
        _ = T ^ 593 := by rw [← pow_mul]; norm_num; ring
        _ ≤ T ^ 600 := pow_le_pow_right₀ hT (by norm_num)
    have hd := trimmed_sample_chord X B P (V a) Z hsmall
    have hE := henergy X B hg hc V
      (fun t => trimmedSample X B P (V t) Z) a T 600
      (by linarith [hs.large]) hCeT hs.fine_card hs.coarse_card hs.kernel
      (fun y hy => (hV y hy).mono (le_self_pow₀ hT (by norm_num))) hspin'
      (fun x _ => hd x)
    have htang (x : G) (hx : x ∈ X.free B ∅) :
        LiftFlatScore.JetAt 8 (fun t => X.coord (V t) (trimmedSample X B P (V t) Z) x)
          a (T ^ 1802) := by
      have hp := (hfield.parent x (Finset.mem_filter.mp hx).1).mono
        (le_self_pow₀ hT (by decide : (600:ℕ) ≠ 0))
      have ht := tangent_jet hp (hspin' x (Finset.mem_filter.mp hx).1)
      apply ht.mono
      have hU : (1 + (2 : ℝ) ^ 16 * (T ^ 600) ^ 2) ≤ T ^ 1201 := by
        rw [← pow_mul, show (600 * 2 : ℕ) = 1200 by decide,
          show T^1201 = T^1200*T from pow_succ T 1200]
        have h1 : 1 ≤ T ^ 1200 := one_le_pow₀ hT
        nlinarith only [h1,mul_le_mul_of_nonneg_left
          (show (2 : ℝ) ^ 16 + 1 ≤ T by linarith [hs.large]) (pow_nonneg hT₀ 1200)]
      calc
        _ = (1 + (2 : ℝ) ^ 16 * (T ^ 600) ^ 2) * T ^ 600 := by ring
        _ ≤ T ^ 1201 * T ^ 600 := by gcongr
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hT (by norm_num)
    have hmu (x : G) : LiftFlatScore.JetAt 8 (fun t => X.mu ⟨B,∅,V t,
        trimmedSample X B P (V t) Z⟩ x) a (T ^ 35) := by
      simpa only [StepTail.mean_unmarked] using hfield.mean x
    refine ⟨hspin',htang,hmu,⟨hE, ?_, ?_, ?_⟩⟩
    · intro i
      have h := affineAt_path_jet X B V (fun t => trimmedSample X B P (V t) Z) a (fun t =>
          X.coord (V t)
        (trimmedSample X B P (V t) Z)) T (T ^ 1802) (T ^ 25)
        hT₀ (by positivity) htang i (fun x _ => hs.row i x) (hfield.affine i)
      apply h.mono
      calc
        _ ≤ T * T * T ^ 1802 + T ^ 25 := by gcongr; exact hs.free_card
        _ ≤ T ^ 1805 := by
          have he := power_budget_add (i := 1804) (j := 25) (by linarith [hs.large] : 2 ≤ T)
            (show T * T * T ^ 1802 ≤ T ^ 1804 by ring_nf; rfl) le_rfl
          exact he
        _ ≤ _ := pow_le_pow_right₀ hT (by norm_num)
    · intro i
      have h := affineAt_path_jet X B V (fun t => trimmedSample X B P (V t) Z) a
        (fun t x => X.mu ⟨B,∅,V t,trimmedSample X B P (V t) Z⟩ x)
        T (T ^ 35) (T ^ 25) hT₀ (by positivity) (fun x _ => hmu x)
        i (fun x _ => hs.row i x) (hfield.affine i)
      apply h.mono
      calc
        _ ≤ T * T * T ^ 35 + T ^ 25 := by gcongr; exact hs.free_card
        _ ≤ T ^ 38 := by
          have he := power_budget_add (i := 37) (j := 25) (by linarith [hs.large] : 2 ≤ T)
            (show T * T * T ^ 35 ≤ T ^ 37 by ring_nf; rfl) le_rfl
          exact he
        _ ≤ _ := pow_le_pow_right₀ hT (by norm_num)
    · intro x hx
      have hsx := (Finset.mem_filter.mp hx).1
      have h := harea (fun t => X.parent (V t) x) (fun t => trimmedSample X B P (V t) Z x)
        a (T ^ 600) (one_le_pow₀ hT) (by rw [norm_sub_rev]; exact hd x)
        ((hfield.parent x hsx).mono (le_self_pow₀ hT (by norm_num))) (hspin' x hsx)
      apply h.mono
      calc
        _ ≤ T * (T ^ 600) ^ 16 := by gcongr
        _ = T ^ 9601 := by rw [← pow_mul]; norm_num; ring
        _ ≤ _ := pow_le_pow_right₀ hT (by norm_num))

end SigmaModel.WindowRetained
