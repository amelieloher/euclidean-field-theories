module

public import Phi44Eps.Proofs.S5.CumulantSigns.Comparison
public import Phi44Eps.Proofs.S5.CumulantSigns.Identity
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S7.FiniteFlow.Proof

/-!
# Induction on the order of the field derivatives

The covariance identities determine two more orders of derivatives of the
negative logarithm. The coupling identity then determines the same orders
for the coupling insertion. The cut field either deletes one of the tested
directions or leaves all of them unchanged.
-/

open Finset MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.CumulantSigns

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Remove the diagonal, which does not change an Ising law. -/
@[expose] public def zeroDiagonal (J : Matrix X X ℝ) : Matrix X X ℝ :=
  fun x y => if x = y then 0 else J x y

omit [Fintype X] in
public theorem zeroDiagonal_ferro {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) :
    IsFerromagnetic (zeroDiagonal J) := by
  refine ⟨Matrix.IsSymm.ext (fun x y => ?_), fun x y h => ?_⟩
  · by_cases h : x = y <;> simp [zeroDiagonal, h, hJ.1.apply y x, Ne.symm]
  · simpa only [zeroDiagonal, ite_eq_right h] using hJ.2 _ _ h

private theorem jet_zeroDiagonal (J : Matrix X X ℝ) (l : List (X → ℝ))
    (hl : ∀ v ∈ l, v ∈ Set.range (basis : X → X → ℝ)) :
    jet l (psi (zeroDiagonal J)) 0 = jet l (psi J) 0 := by
  by_cases hn : l.reverse.length = 0
  · have he := List.length_eq_zero_iff.1 (by simpa only [List.length_reverse] using hn : l.length = 0)
    simp [he, jet, psi_zero]
  · obtain ⟨x, hx⟩ := basis_list hl
    have hJ := (isingNormalisation X 1 one_pos J 0).1 (zeroDiagonal J)
      (fun a b h => ite_eq_right h)
    have h₁ := psi_jet (zeroDiagonal J) 0 (Nat.pos_of_ne_zero hn) x
    have h₂ := psi_jet J 0 (Nat.pos_of_ne_zero hn) x
    rw [← hx, hJ] at h₁
    rw [← hx] at h₂
    exact h₁.trans h₂.symm

/-- Only the off-diagonal entries enter the Ising comparison. -/
public theorem jet_mono_offDiagonal (m : ℕ)
    (hchi : ∀ J : Matrix X X ℝ, IsFerromagnetic J → ∀ u v, PositiveJets (Set.range basis) m (chi J u v))
    {J K : Matrix X X ℝ} (hJ : IsFerromagnetic J) (hK : IsFerromagnetic K)
    (hJK : ∀ a b, a ≠ b → J a b ≤ K a b)
    {l : List (X → ℝ)} (hl : l.length ≤ m) (hA : ∀ v ∈ l, v ∈ Set.range (basis : X → X → ℝ)) :
    NonnegReal (jet l (psi K) 0 - jet l (psi J) 0) := by
  have he (a b : X) : zeroDiagonal J a b ≤ zeroDiagonal K a b := by
    by_cases h : a = b
    · simp [zeroDiagonal, h]
    · simpa only [zeroDiagonal, ite_eq_right h] using hJK a b h
  have h := jet_mono_of_chi m hchi (zeroDiagonal_ferro hJ) (zeroDiagonal_ferro hK) he hl hA
  rwa [jet_zeroDiagonal K l hA, jet_zeroDiagonal J l hA] at h

omit [Fintype X] in
private theorem masked_list (S : Finset X) (l : List (X → ℝ)) (h : ∀ v ∈ l, v ∈ Set.range (basis : X → X → ℝ)) :
    l.map (maskL S) = l ∨ (0 : X → ℝ) ∈ l.map (maskL S) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons v l ih =>
    obtain ⟨x, rfl⟩ := h v List.mem_cons_self
    by_cases hx : x ∈ S
    · exact Or.inr (by simp only [List.map_cons, maskL_basis S x, ite_eq_left hx, List.mem_cons, true_or])
    · rcases ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) with he | hz
      · exact Or.inl (by rw [List.map_cons, maskL_basis, ite_eq_right hx, he])
      · exact Or.inr (List.mem_cons_of_mem _ hz)

private theorem jet_cutPsi (J : Matrix X X ℝ) (U : Finset (Option X)) (l : List (X → ℝ)) :
    jet l (cutPsi J U) 0 = jet (l.map (maskL (removed U))) (psi (cut (removed U) J)) 0 := by
  rw [cutPsi, jet_comp l _ (psi_smooth _), Function.comp_apply, map_zero]

private theorem cutPsi_positive (m : ℕ) {J : Matrix X X ℝ} {U : Finset (Option X)}
    (hp : PositiveJets (Set.range basis) m (psi (cut (removed U) J))) :
    PositiveJets (Set.range basis) m (cutPsi J U) := by
  intro l hl hA
  rw [jet_cutPsi]
  rcases masked_list (removed U) l hA with he | hz
  · rw [he]
    exact hp l hl hA
  · rw [jet_eq_zero_of_mem_zero _ hz]
    exact ⟨le_rfl, rfl⟩

omit [DecidableEq X] in
private theorem jet_sub (l : List (X → ℝ)) {f g : (X → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    jet l (f - g) = jet l f - jet l g := by
  have he : f - g = f + (fun _ => -1) * g := by funext h; simp [sub_eq_add_neg]
  have hng : ContDiff ℝ ∞ ((fun _ => -1) * g) := contDiff_const.mul hg
  rw [he, jet_add l hf hng, jet_const_mul l _ hg]
  funext h
  simp [sub_eq_add_neg]

omit [Fintype X] in
private theorem cut_le_offDiagonal {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (S : Finset X) (x y : X) (h : x ≠ y) :
    cut S J x y ≤ J x y := by
  unfold cut
  split_ifs
  · exact hJ.2 _ _ h
  · exact le_rfl

private theorem clusterExp_positive (m : ℕ)
    (hpsi : ∀ J : Matrix X X ℝ, IsFerromagnetic J → PositiveJets (Set.range basis) m (psi J))
    (hchi : ∀ J : Matrix X X ℝ, IsFerromagnetic J → ∀ u v, PositiveJets (Set.range basis) m (chi J u v))
    {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (U : Finset (Option X)) :
    PositiveJets (Set.range basis) m (clusterExp J U) := by
  have hs : ContDiff ℝ ∞ (psi J - cutPsi J U) := (psi_smooth J).sub (cutPsi_smooth J U)
  have hp : PositiveJets (Set.range basis) m (psi J - cutPsi J U) := by
    intro l hl hA
    rw [jet_sub l (psi_smooth J) (cutPsi_smooth J U), Pi.sub_apply, jet_cutPsi]
    rcases masked_list (removed U) l hA with he | hz
    · rw [he]
      exact jet_mono_offDiagonal m hchi (cut_ferro _ hJ) hJ (cut_le_offDiagonal hJ _) hl hA
    · rw [jet_eq_zero_of_mem_zero _ hz, Pi.zero_apply, sub_zero]
      exact hpsi J hJ l hl hA
  have h₂ : PositiveJets (Set.range (basis : X → X → ℝ)) m (fun _ => 2) :=
    PositiveJets.const m ⟨by norm_num, by norm_num⟩
  exact PositiveJets.exp (contDiff_const.mul hs) (PositiveJets.mul contDiff_const hs h₂ hp)

private theorem psi_first_zero (J : Matrix X X ℝ) (x : X) : direction (basis x) (psi J) 0 = 0 := by
  have h := FiniteFlow.integral_prod_eq_zero_of_odd ENNReal.zero_lt_top 1 J (fun _ : Unit => x) {()} (by simp)
  have hz : ∫ φ, φ x ∂ferroLaw ⊤ 1 J 0 = 0 := by simpa only [prod_singleton] using h
  rw [direction_psi, hz, Complex.ofReal_zero, mul_zero]

private theorem cutPsi_first_zero (J : Matrix X X ℝ) (U : Finset (Option X)) (x : X) :
    direction (basis x) (cutPsi J U) 0 = 0 := by
  have h := jet_cutPsi J U [basis x]
  simp only [List.map_cons, List.map_nil, jet] at h
  rw [h, maskL_basis]
  by_cases hx : x ∈ removed U
  · rw [ite_eq_left hx, direction_zero_arg, Pi.zero_apply]
  · rw [ite_eq_right hx, psi_first_zero]

private theorem positive_sum {κ : Type} (s : Finset κ) {f : κ → (X → ℝ) → ℂ} {m : ℕ}
    (hs : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (hp : ∀ i ∈ s, PositiveJets (Set.range basis) m (f i)) :
    PositiveJets (Set.range basis) m (fun h => ∑ i ∈ s, f i h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (PositiveJets.const (A := Set.range (basis : X → X → ℝ)) m (z := 0) ⟨le_rfl, rfl⟩)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    have hsm : ContDiff ℝ ∞ (fun h => ∑ i ∈ s, f i h) :=
      ContDiff.sum fun j hj => hs j (mem_insert_of_mem hj)
    exact PositiveJets.add (hs i (mem_insert_self i s)) hsm (hp i (mem_insert_self i s))
      (ih (fun j hj => hs j (mem_insert_of_mem hj)) fun j hj => hp j (mem_insert_of_mem hj))

private theorem weighted_positive {m : ℕ} {f : (X → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : PositiveJets (Set.range basis) m f) {w : ℝ} (hw : 0 ≤ w) :
    PositiveJets (Set.range basis) m ((fun _ => (w : ℂ)) * f) :=
  PositiveJets.mul contDiff_const hf (PositiveJets.const m ⟨hw, Complex.ofReal_im _⟩) hp

private theorem even_induction (k : ℕ) :
    (∀ J : Matrix X X ℝ, IsFerromagnetic J → PositiveJets (Set.range basis) (2 * k) (psi J)) ∧
    (∀ J : Matrix X X ℝ, IsFerromagnetic J → ∀ x y, PositiveJets (Set.range basis) (2 * k) (chi J x y)) := by
  induction k with
  | zero =>
    have hz (f : (X → ℝ) → ℂ) (h : f 0 = 0) : PositiveJets (Set.range basis) (2 * 0) f := by
      intro l hl _
      have he : l = [] := List.length_eq_zero_iff.1 (by omega)
      simp only [he, jet, h]
      exact ⟨le_rfl, rfl⟩
    exact ⟨fun J _ => hz _ (psi_zero J), fun J _ x y => hz _ (chi_zero J x y)⟩
  | succ k ih =>
    have hpExp (J : Matrix X X ℝ) (hJ : IsFerromagnetic J) (U : Finset (Option X)) :
        PositiveJets (Set.range basis) (2 * k) (clusterExp J U) :=
      clusterExp_positive _ ih.1 ih.2 hJ U
    have hp (J : Matrix X X ℝ) (hJ : IsFerromagnetic J) :
        PositiveJets (Set.range basis) (2 * (k + 1)) (psi J) := by
      obtain ⟨w, hw, hcov, _⟩ := cluster_derivatives hJ
      rintro (_ | ⟨v, _ | ⟨u, l⟩⟩) hl hA
      · simp only [jet, psi_zero]
        exact ⟨le_rfl, rfl⟩
      · obtain ⟨x, rfl⟩ := hA v List.mem_cons_self
        simp only [jet, psi_first_zero]
        exact ⟨le_rfl, rfl⟩
      · obtain ⟨x, rfl⟩ := hA v List.mem_cons_self
        obtain ⟨y, rfl⟩ := hA u (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [jet, hcov]
        exact positive_sum univ (fun U _ => contDiff_const.mul (clusterExp_smooth J U))
          (fun U _ => weighted_positive (clusterExp_smooth J U) (hpExp J hJ U) (hw y x U))
          l (by simp only [List.length_cons] at hl; omega) fun v hv =>
            hA v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
    refine ⟨hp, fun J hJ x y => ?_⟩
    obtain ⟨w, hw, _, hins⟩ := cluster_derivatives hJ
    rintro (_ | ⟨v, l⟩) hl hA
    · simp only [jet, chi_zero]
      exact ⟨le_rfl, rfl⟩
    · obtain ⟨z, rfl⟩ := hA v List.mem_cons_self
      have hh (a b c : X) (U : Finset (Option X)) :
          PositiveJets (Set.range basis) (2 * k + 1)
            (((fun _ => (w a b U : ℂ)) * clusterExp J U) * direction (basis c) (cutPsi J U)) := by
        have hn : 2 * k + 1 + 1 ≤ 2 * (k + 1) := by omega
        have hg := (cutPsi_positive _ (hp _ (cut_ferro _ hJ)) : PositiveJets (Set.range basis) (2 * (k + 1)) (cutPsi J U))
        have hf := weighted_positive (clusterExp_smooth J U) (hpExp J hJ U) (hw a b U)
        exact PositiveJets.mul_vanishing (contDiff_const.mul (clusterExp_smooth J U))
          (direction_smooth _ (cutPsi_smooth J U))
          (fun s hs => hf s (Nat.le_of_lt_succ hs)) ((hg.mono hn).direction ⟨c, rfl⟩) (cutPsi_first_zero J U c)
      let F (a b c : X) (U : Finset (Option X)) : (X → ℝ) → ℂ :=
        ((fun _ => (w a b U : ℂ)) * clusterExp J U) * direction (basis c) (cutPsi J U)
      have hs (a b c : X) (U : Finset (Option X)) : ContDiff ℝ ∞ (F a b c U) :=
        (contDiff_const.mul (clusterExp_smooth J U)).mul (direction_smooth _ (cutPsi_smooth J U))
      have hsum (a b c : X) : PositiveJets (Set.range basis) (2 * k + 1) (fun h => ∑ U, F a b c U h) :=
        positive_sum univ (fun U _ => hs a b c U) (fun U _ => hh a b c U)
      rw [jet, hins]
      exact PositiveJets.add (ContDiff.sum fun U _ => hs x z y U) (ContDiff.sum fun U _ => hs y z x U)
        (hsum x z y) (hsum y z x) l (by simp only [List.length_cons] at hl; omega)
        (fun a ha => hA a (List.mem_cons_of_mem _ ha))

/-- The nonnegative jets of the Ising logarithm and of its coupling derivative. -/
public theorem isingPositiveJets (m : ℕ) :
    (∀ J : Matrix X X ℝ, IsFerromagnetic J → PositiveJets (Set.range basis) m (psi J)) ∧
    (∀ J : Matrix X X ℝ, IsFerromagnetic J → ∀ x y, PositiveJets (Set.range basis) m (chi J x y)) := by
  have h := even_induction (X := X) m
  have hm : m ≤ 2 * m := by omega
  exact ⟨fun J hJ => (h.1 J hJ).mono hm, fun J hJ x y => (h.2 J hJ x y).mono hm⟩

end Phi44Eps.Proofs.CumulantSigns
