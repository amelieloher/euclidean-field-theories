module

public import SigmaModel.Proofs.Pin.SourceModerate.Algebra
public import SigmaModel.Proofs.Pin.SourceModerate.Derivatives

/-! The ambient source and its uniform polynomial jet estimate, L4400–L4411. -/

public section

namespace SigmaModel.PinSourceModerateProof

open Bg LiftFlatScore LiftUncutSmoothProof Filter
open scoped Matrix Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev AmbientKernel (X Y : Type) (n : ℕ) :=
  LiftLabel X n → LiftLabel Y n → (X ⊕ Y → Amb n) → ℝ

def ambientAlong (G : AmbientKernel X Y n) (a b : LiftLabel Y n)
    (x : LiftLabel X n) (u : X ⊕ Y → Amb n) : ℝ :=
  (∑ i : LiftLabel X n, G i a u * ambientRotation (Sum.inl i.1, i.2) (G x b) u) +
    ambientRotation (Sum.inr a.1, a.2) (G x b) u

/-- Ambient expression for the source with the two physical derivatives taken first. -/
def ambientSource (G : AmbientKernel X Y n) (V : Config Y n)
    (S : PinSource Y n) (u : X ⊕ Y → Amb n) (x : LiftLabel X n) : ℝ :=
  match S with
  | .inl a => ∑ b, G x b u * pinVertical V (pinBasis a) b
  | .inr (a,b) =>
    (∑ j, G x j u * pinComm (pinBasis a) (pinBasis b) j) -
      pinComm (fun i => G i a u) (fun i => G i b u) x +
      ambientAlong G a b x u - ambientAlong G b a x u

private theorem along_trace (G : AmbientKernel X Y n) (U : LiftKernel X Y n)
    (q : Config X n) (V : Config Y n) (a b : LiftLabel Y n) (x : LiftLabel X n)
    (hs : ∀ i j, DifferentiableAt ℝ (G i j) (ambientConfig (Sum.elim q V)))
    (he : ∀ i j, ∀ᶠ p in 𝓝 (Sum.elim q V),
      G i j (ambientConfig p) = U (p ∘ Sum.inl) (p ∘ Sum.inr) i j) :
    ambientAlong G a b x (ambientConfig (Sum.elim q V)) =
      liftAlong U (pinBasis a) (fun r W => (U r W *ᵥ pinBasis b) x) q V := by
  classical
  have hval i j : G i j (ambientConfig (Sum.elim q V)) = U q V i j :=
    (he i j).self_of_nhds
  have hleft i := basis_left_trace i q V (G x b) (fun r W => U r W x b)
    (hs x b) (he x b)
  have hright := basis_right_trace a q V (G x b) (fun r W => U r W x b)
    (hs x b) (he x b)
  unfold ambientAlong liftAlong
  simp only [pinBasis, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hright]
  simp_rw [← hleft, hval]
  congr 1
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The source expression agrees with the source defined using physical derivatives. -/
theorem ambientSource_trace (G : AmbientKernel X Y n) (U : LiftKernel X Y n)
    (q : Config X n) (V : Config Y n) (S : PinSource Y n) (x : LiftLabel X n)
    (hs : ∀ i j, DifferentiableAt ℝ (G i j) (ambientConfig (Sum.elim q V)))
    (he : ∀ i j, ∀ᶠ p in 𝓝 (Sum.elim q V),
      G i j (ambientConfig p) = U (p ∘ Sum.inl) (p ∘ Sum.inr) i j) :
    ambientSource G V S (ambientConfig (Sum.elim q V)) x = pinSource U q V S x := by
  classical
  have hval i j : G i j (ambientConfig (Sum.elim q V)) = U q V i j :=
    (he i j).self_of_nhds
  cases S with
  | inl a =>
    simp [ambientSource, pinSource, Matrix.mulVec, dotProduct, hval]
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    simp only [ambientSource, pinSource, pinBracket, hval,
      along_trace G U q V a b x hs he, along_trace G U q V b a x hs he]
    simp only [pinBasis, Matrix.mulVec_single_one, Matrix.mulVec, dotProduct]
    rfl

private theorem sum_product_jet {E I : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {p : E} {A B : ℝ}
    {f g : I → E → ℝ} (hf : ∀ i, LiftFlatScore.JetAt r (f i) p A)
    (hg : ∀ i, LiftFlatScore.JetAt r (g i) p B) :
    LiftFlatScore.JetAt r (fun u => ∑ i, f i u * g i u) p
      ((Fintype.card I : ℝ)* (2^r*A*B)) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    LiftFlatScore.JetAt.sum Finset.univ fun i _ => (hf i).mul (hg i)

/-- The source uses at most quadratic products of uncut coefficient jets and one
additional derivative. The size factor is linear in the number of labels. -/
theorem ambientSource_jet (n r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (G : AmbientKernel X Y n)
      (q : Config X n) (V : Config Y n) (S : PinSource Y n) (x : LiftLabel X n)
      (B : ℝ), 1 ≤ B →
      (∀ i j, LiftFlatScore.JetAt (r+1) (G i j) (ambientConfig (Sum.elim q V)) B) →
      LiftFlatScore.JetAt r (fun u => ambientSource G V S u x)
        (ambientConfig (Sum.elim q V))
        (C * (1 + Fintype.card (LiftLabel X n) + Fintype.card (LiftLabel Y n)) * B^2) := by
  obtain ⟨T, hT, hrot⟩ := ambientRotation_jet n r
  obtain ⟨H, hH, hcomm⟩ := comm_jet n r
  obtain ⟨A, hA, hvert⟩ := vertical_bound n
  let C := 1 + 2^r*A + 2^r*H + H + 2*(2^r*T+T)
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2^r*A by positivity, show 0 ≤ 2^r*H by positivity,
      show 0 ≤ 2*(2^r*T+T) by positivity]
  refine ⟨C, hC, ?_⟩
  intro X Y _ _ G q V S x B hB hG
  let p := ambientConfig (Sum.elim q V)
  let N₁ := (Fintype.card (LiftLabel X n) : ℝ)
  let N₂ := (Fintype.card (LiftLabel Y n) : ℝ)
  let N := 1 + N₁ + N₂
  have hN₁' : 0 ≤ N₁ := by dsimp [N₁]; positivity
  have hN₂' : 0 ≤ N₂ := by dsimp [N₂]; positivity
  have hN : 1 ≤ N := by dsimp [N]; linarith
  have hN₁ : N₁ ≤ N := by dsimp [N]; linarith
  have hN₂ : N₂ ≤ N := by dsimp [N]; linarith
  have hB' : 0 ≤ B := by linarith
  have hG' i j := lower_jet (hG i j) (Nat.le_succ r)
  have hder (a : LiftLabel (X ⊕ Y) n) i j :
      LiftFlatScore.JetAt r (ambientRotation a (G i j)) p (T*B) :=
    hrot a (G i j) (Sum.elim q V) (hG i j)
  have halong (a b : LiftLabel Y n) :
      LiftFlatScore.JetAt r (ambientAlong G a b x) p ((2^r*T+T)*N*B^2) := by
    have h := (sum_product_jet (fun i : LiftLabel X n => hG' i a)
      (fun i => hder (Sum.inl i.1,i.2) x b)).add (hder (Sum.inr a.1,a.2) x b)
    refine h.mono ?_
    change N₁ * (2^r*B*(T*B)) + T*B ≤ _
    calc
      _ ≤ N * (2^r*B*(T*B)) + T * (N * B^2) := by
        gcongr
        exact (le_self_pow₀ hB (by decide)).trans (le_mul_of_one_le_left (by positivity) hN)
      _ = _ := by ring
  cases S with
  | inl a =>
    have h := sum_product_jet (fun j : LiftLabel Y n => hG' x j)
      (fun j => (LiftFlatScore.JetAt.const r (pinVertical V (pinBasis a) j) p).mono
        (hvert Y V a j))
    refine h.mono ?_
    change N₂ * (2^r*B*A) ≤ C*N*B^2
    have hCA : 2^r*A ≤ C := by
      dsimp [C]
      linarith [show 0 ≤ 2^r*H by positivity, show 0 ≤ 2*(2^r*T+T) by positivity]
    calc
      _ = (2^r*A)*N₂*B := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hB (by decide)
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    have hconst := hcomm (E := X ⊕ Y → Amb n) (p := p)
      (fun _ => pinBasis a) (fun _ => pinBasis b) zero_le_one zero_le_one
      (basis_jet p a) (basis_jet p b)
    have h₁ := sum_product_jet (fun j : LiftLabel Y n => hG' x j)
      (fun j => (hconst j).mono (by simp : H*1*1 ≤ H))
    have h₂ := hcomm (fun u i => G i a u) (fun u i => G i b u) hB' hB'
      (fun i => hG' i a) (fun i => hG' i b) x
    have h := ((h₁.sub h₂).add (halong a b)).sub (halong b a)
    refine h.mono ?_
    change N₂*(2^r*B*H) + H*B*B + (2^r*T+T)*N*B^2 + (2^r*T+T)*N*B^2 ≤ C*N*B^2
    calc
      _ ≤ (2^r*H)*N*B^2 + H*N*B^2 +
          (2^r*T+T)*N*B^2 + (2^r*T+T)*N*B^2 := by
        have hfirst : N₂*(2^r*B*H) ≤ (2^r*H)*N*B^2 := by
          calc
            _ = (2^r*H)*N₂*B := by ring
            _ ≤ _ := by gcongr; exact le_self_pow₀ hB (by decide)
        have hsecond : H*B*B ≤ H*N*B^2 := by
          calc
            _ = H*B^2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (by linarith) hN) (sq_nonneg B)
        exact add_le_add_left (add_le_add_left (add_le_add hfirst hsecond) _) _
      _ ≤ _ := by
        dsimp [C]
        have hh : 0 ≤ (1+2^r*A)*N*B^2 := by positivity
        nlinarith only [hh]

end

end SigmaModel.PinSourceModerateProof
