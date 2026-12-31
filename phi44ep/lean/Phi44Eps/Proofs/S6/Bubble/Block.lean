module

public import Phi44Eps.Statements.S5.FiniteStatements
public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.Lower.Proof
import Phi44Eps.Proofs.S6.Lower.Symmetry
import Phi44Eps.Proofs.S6.Upper.Proof
import Mathlib.Logic.Equiv.Prod

/-!
# Blocks of signs (paper, proof of Proposition 6.1, lines 1184–1194)

For a finite ferromagnet with a transitive symmetry group the signs of the blocks (e.ferro.block) have a transitive symmetry group too, so Lemma 6.3 holds for them. The two-point function and the fourth
cumulant of the block spins `φ_N` are sums over the signs of the blocks. The correlation of two different signs depends only on their sites, which gives `B/(3g)` in terms of the two-point function of `φ_N`.

* `sum_fin_four`: a sum over families of four elements.
* `block_bounds`: the two bounds (e.bubble.blocks) for the block spins.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Bubble

/-- Families of four elements. -/
private def famEquiv (A : Type*) : (Fin 4 → A) ≃ A × A × A × A where
  toFun c := (c 0, c 1, c 2, c 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem sum_fin_four {A : Type*} [Fintype A] (f : (Fin 4 → A) → ℝ) : ∑ c, f c = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  classical
  rw [← (famEquiv A).symm.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

variable {X : Type} [Fintype X] [DecidableEq X] {g : ℝ≥0∞} {J : Matrix X X ℝ} {N : ℕ}

/-! ### Symmetries of the couplings of the signs -/

omit [Fintype X] in
/-- A symmetry of `J` and permutations of the signs at every site preserve the couplings. -/
private theorem blockMatrix_perm {τ : Equiv.Perm X} (hτ : ∀ a b, J (τ a) (τ b) = J a b) (π : X → Equiv.Perm (Fin N)) (p q : X × Fin N) :
    blockMatrix g J N (Equiv.prodShear τ π p) (Equiv.prodShear τ π q) = blockMatrix g J N p q := by
  simp only [blockMatrix, Equiv.prodShear_apply, hτ, τ.injective.eq_iff]

omit [Fintype X] in
private theorem hasTransitiveSymmetry_block (hT : HasTransitiveSymmetry J) : HasTransitiveSymmetry (blockMatrix g J N) := by
  rintro ⟨x, a⟩ ⟨y, b⟩
  obtain ⟨τ, h1, h2⟩ := hT x y
  refine ⟨Equiv.prodShear τ fun _ => Equiv.swap a b, ?_, blockMatrix_perm h2 _⟩
  simp only [Equiv.prodShear_apply, h1, Equiv.swap_apply_left]

/-- Two signs at different sites. -/
private theorem twoPoint_offsite {x y : X} (hxy : x ≠ y) (a b a' b' : Fin N) :
    signTwoPoint (blockMatrix g J N) (x, a) (y, b) = signTwoPoint (blockMatrix g J N) (x, a') (y, b') := by
  have h := SignsLower.signTwoPoint_perm (J := blockMatrix g J N)
    (blockMatrix_perm (τ := Equiv.refl X) (fun _ _ => rfl) fun z => if z = x then Equiv.swap a a' else Equiv.swap b b') (x, a) (y, b)
  simpa only [Equiv.prodShear_apply, Equiv.refl_apply, ite_true, ite_eq_right hxy.symm, Equiv.swap_apply_left] using h.symm

/-- Two different signs at one site. -/
private theorem twoPoint_onsite (x : X) {a b a' b' : Fin N} (hab : a ≠ b) (hab' : a' ≠ b') :
    signTwoPoint (blockMatrix g J N) (x, a) (x, b) = signTwoPoint (blockMatrix g J N) (x, a') (x, b') := by
  have h := SignsLower.signTwoPoint_perm (J := blockMatrix g J N)
    (blockMatrix_perm (τ := Equiv.refl X) (fun _ _ => rfl) fun _ => (Equiv.swap a a').trans (Equiv.swap (Equiv.swap a a' b) b')) (x, a) (x, b)
  have h1 : a' ≠ Equiv.swap a a' b := fun e => hab ((Equiv.swap a a').injective ((Equiv.swap_apply_left a a').trans e))
  simpa only [Equiv.prodShear_apply, Equiv.refl_apply, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hab'] using h.symm

private theorem twoPoint_self (p : X × Fin N) : signTwoPoint (blockMatrix g J N) p p = 1 := by
  have := Signs.isProbabilityMeasure_ferroLaw_top 1 (blockMatrix g J N) 0
  rw [signTwoPoint, ferroTwoPoint, Signs.ferroExpect_top]
  simp only [Signs.signField_mul_self zero_le_one, mul_one]
  exact div_self (Signs.sum_signWeight_pos _ _ _).ne'

/-! ### The moments and the cumulants of the block spins -/

/-- `G_N(x,y) = η_N² ∑_{a,b} E[σ(x,a)σ(y,b)]`. -/
private theorem blockPair_eq (x y : X) :
    ∫ σ, signBlockSpin g N σ x * signBlockSpin g N σ y ∂signLaw (blockMatrix g J N) =
      blockScale g N ^ 2 * ∑ a, ∑ b, signTwoPoint (blockMatrix g J N) (x, a) (y, b) := by
  have e (σ : X × Fin N → ℝ) : signBlockSpin g N σ x * signBlockSpin g N σ y = blockScale g N ^ 2 * ∑ a, ∑ b, σ (x, a) * σ (y, b) := by
    rw [signBlockSpin, signBlockSpin, mul_mul_mul_comm, ← sq, sum_mul_sum]
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun _ _ => Signs.integrable_ferroLaw_top _ _ _ _]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun _ _ => Signs.integrable_ferroLaw_top _ _ _ _]
  rfl

/-- `V_{2,N} = η_N⁴ ∑ V₂`. -/
private theorem blockCumulant_eq (x : Fin 4 → X) :
    -jointCumulant (signLaw (blockMatrix g J N)) (fun i σ => signBlockSpin g N σ (x i)) =
      blockScale g N ^ 4 * ∑ c : Fin 4 → Fin N, signedCumulant (signLaw (blockMatrix g J N)) fun i => (x i, c i) := by
  have h := (jointCumulantMultilinear _ (signLaw (blockMatrix g J N)) (Fin 4) (Fin N) (fun _ _ => blockScale g N) (fun i a σ => σ (x i, a))
    fun c Q => Signs.integrable_ferroLaw_top _ _ _ _).2
  simp only [← mul_sum] at h
  simp only [signBlockSpin]
  rw [h]
  simp only [signedCumulant, prod_const, card_univ, Fintype.card_fin, Nat.reduceDiv, Nat.reduceSub, pow_one, neg_one_mul, sum_neg_distrib, mul_neg]

private theorem sum_reorder {A B : Type*} [Fintype A] [Fintype B] (F : A → B → A → B → A → B → A → ℝ) :
    ∑ x₂, ∑ x₃, ∑ x₄, ∑ a, ∑ b, ∑ c, ∑ d, F a x₂ b x₃ c x₄ d = ∑ a, ∑ x₂, ∑ b, ∑ x₃, ∑ c, ∑ x₄, ∑ d, F a x₂ b x₃ c x₄ d := by
  have h2 (f : B → B → A → ℝ) : ∑ y, ∑ z, ∑ a, f y z a = ∑ a, ∑ y, ∑ z, f y z a :=
    (sum_congr rfl fun y _ => sum_comm).trans sum_comm
  have h3 (f : B → B → B → A → ℝ) : ∑ x, ∑ y, ∑ z, ∑ a, f x y z a = ∑ a, ∑ x, ∑ y, ∑ z, f x y z a :=
    (sum_congr rfl fun x _ => h2 (f x)).trans sum_comm
  rw [h3]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x₂ _ => ?_
  rw [h2]
  exact sum_congr rfl fun b _ => sum_congr rfl fun x₃ _ => sum_comm

/-- `∑_{x₂,x₃,x₄} V_{2,N}(u,x₂,x₃,x₄) = N η_N⁴ ∑_{v₂,v₃,v₄} V₂(p,v₂,v₃,v₄)` for a sign `p`. -/
private theorem sum_blockCumulant (hT : HasTransitiveSymmetry J) (u : X) (p : X × Fin N) :
    ∑ x₂, ∑ x₃, ∑ x₄, -jointCumulant (signLaw (blockMatrix g J N)) (fun i σ => signBlockSpin g N σ (![u, x₂, x₃, x₄] i)) =
      N * blockScale g N ^ 4 * ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw (blockMatrix g J N)) ![p, v₂, v₃, v₄] := by
  have e (x₂ x₃ x₄ : X) (a b c d : Fin N) : (fun i => (![u, x₂, x₃, x₄] i, ![a, b, c, d] i)) = ![(u, a), (x₂, b), (x₃, c), (x₄, d)] := by
    funext i
    fin_cases i <;> rfl
  have h (a : Fin N) := SignsLower.sum_signedCumulant_eq (hasTransitiveSymmetry_block (g := g) (N := N) hT) p (u, a)
  have h1 : ∑ a : Fin N, ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw (blockMatrix g J N)) ![(u, a), v₂, v₃, v₄] =
      N * ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw (blockMatrix g J N)) ![p, v₂, v₃, v₄] := by
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_right_comm, ← h1, mul_comm]
  simp only [blockCumulant_eq, sum_fin_four, e, ← mul_sum]
  congr 1
  simp only [Fintype.sum_prod_type]
  exact sum_reorder fun a x₂ b x₃ c x₄ d => signedCumulant (signLaw (blockMatrix g J N)) ![(u, a), (x₂, b), (x₃, c), (x₄, d)]

/-! ### The bubble of the signs -/

/-- `B/(3g)` in terms of the two-point function of the block spins (lines 1191–1194). -/
private theorem bubble_block (h0 : 0 < g) (h1 : g < ⊤) (hN : 2 ≤ N) (u : X) (a₀ : Fin N) :
    (3 * g.toReal)⁻¹ * ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q ^ 2 =
      (3 * g.toReal)⁻¹ + ∑ y ∈ univ.erase u, (∫ σ, signBlockSpin g N σ u * signBlockSpin g N σ y ∂signLaw (blockMatrix g J N)) ^ 2 +
        N / (N - 1) * (∫ σ, signBlockSpin g N σ u * signBlockSpin g N σ u ∂signLaw (blockMatrix g J N) - N * blockScale g N ^ 2) ^ 2 := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hκ := blockScale_pow_four h0 h1 (two_pos.trans_le hN)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin N, a₀ ≠ b₀ := by
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    obtain ⟨b, hb⟩ := exists_ne a₀
    exact ⟨b, hb.symm⟩
  have hcard (a : Fin N) : ((univ.erase a).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, Nat.cast_sub (one_le_two.trans hN), Nat.cast_one]
  rw [Fintype.sum_prod_type, ← add_sum_erase univ _ (mem_univ u), mul_add, add_right_comm]
  set c := signTwoPoint (blockMatrix g J N) (u, a₀) (u, b₀) with hc
  have hon (a b : Fin N) (hab : a ≠ b) : signTwoPoint (blockMatrix g J N) (u, a) (u, b) = c := twoPoint_onsite u hab hb₀
  -- one site
  have e1 : ∑ b, signTwoPoint (blockMatrix g J N) (u, a₀) (u, b) ^ 2 = 1 + (N - 1) * c ^ 2 := by
    rw [← add_sum_erase univ _ (mem_univ a₀), twoPoint_self, one_pow,
      sum_congr rfl fun b hb => by rw [hon a₀ b (ne_of_mem_erase hb).symm], sum_const, nsmul_eq_mul, hcard]
  have e2 : ∫ σ, signBlockSpin g N σ u * signBlockSpin g N σ u ∂signLaw (blockMatrix g J N) = blockScale g N ^ 2 * (N * (1 + (N - 1) * c)) := by
    rw [blockPair_eq]
    congr 1
    have (a : Fin N) : ∑ b, signTwoPoint (blockMatrix g J N) (u, a) (u, b) = 1 + (N - 1) * c := by
      rw [← add_sum_erase univ _ (mem_univ a), twoPoint_self,
        sum_congr rfl fun b hb => by rw [hon a b (ne_of_mem_erase hb).symm], sum_const, nsmul_eq_mul, hcard]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- two sites
  have e3 : (3 * g.toReal)⁻¹ * ∑ y ∈ univ.erase u, ∑ b, signTwoPoint (blockMatrix g J N) (u, a₀) (y, b) ^ 2 =
      ∑ y ∈ univ.erase u, (∫ σ, signBlockSpin g N σ u * signBlockSpin g N σ y ∂signLaw (blockMatrix g J N)) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have hoff (a b : Fin N) := twoPoint_offsite (g := g) (J := J) (ne_of_mem_erase hy).symm a b a₀ a₀
    simp only [blockPair_eq, hoff, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hκ]
    ring
  rw [e1, e2, e3, ← hκ]
  field_simp
  ring

/-- **The bounds (e.bubble.blocks), line 1190, for the block spins**, with `B/(3g)` written as in line 1194. -/
theorem block_bounds (hJ : IsFerromagnetic (blockMatrix g J N)) (hT : HasTransitiveSymmetry J) (h0 : 0 < g) (h1 : g < ⊤) (hN : 2 ≤ N) (u : X) :
    let G : X → ℝ := fun y => ∫ σ, signBlockSpin g N σ u * signBlockSpin g N σ y ∂signLaw (blockMatrix g J N)
    let B : ℝ := (3 * g.toReal)⁻¹ + ∑ y ∈ univ.erase u, G y ^ 2 + N / (N - 1) * (G u - N * blockScale g N ^ 2) ^ 2
    let S : ℝ := ∑ x₂, ∑ x₃, ∑ x₄, -jointCumulant (signLaw (blockMatrix g J N)) fun i σ => signBlockSpin g N σ (![u, x₂, x₃, x₄] i)
    (∑ y, G y) ^ 4 / 4 ≤ B * S ∧ B * S ≤ 12 * (∑ y, G y) ^ 4 := by
  intro G B S
  let a₀ : Fin N := ⟨0, two_pos.trans_le hN⟩
  have hTs := hasTransitiveSymmetry_block (g := g) (N := N) hT
  obtain ⟨-, hl⟩ := signBoundsLower _ _ hJ hTs (u, a₀)
  have hu := signBoundsUpper _ _ hJ hTs (u, a₀)
  have hB : B = (3 * g.toReal)⁻¹ * ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q ^ 2 := (bubble_block h0 h1 hN u a₀).symm
  have hS : S = _ := sum_blockCumulant hT u (u, a₀)
  have hχ : ∑ y, G y = N * blockScale g N ^ 2 * ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q := by
    have h (a : Fin N) : ∑ q, signTwoPoint (blockMatrix g J N) (u, a) q = ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q :=
      SignsLower.sum_signTwoPoint_eq hTs (fun t => t) (u, a₀) (u, a)
    simp only [G, blockPair_eq, ← mul_sum]
    rw [sum_comm]
    simp only [← Fintype.sum_prod_type, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hB1 : 0 < ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨(u, a₀), mem_univ _, by rw [twoPoint_self]; norm_num⟩
  rw [hB, hS, hχ, ← blockScale_pow_four h0 h1 (two_pos.trans_le hN)]
  set χ := ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q
  set B' := ∑ q, signTwoPoint (blockMatrix g J N) (u, a₀) q ^ 2
  set S' := ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw (blockMatrix g J N)) ![(u, a₀), v₂, v₃, v₄]
  set η := blockScale g N
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ hB1] at hu
  have hK : 0 ≤ (N : ℝ) ^ 4 * η ^ 8 := by positivity
  constructor
  · calc _ = (N : ℝ) ^ 4 * η ^ 8 * (χ ^ 4 / 4) := by ring
      _ ≤ (N : ℝ) ^ 4 * η ^ 8 * (B' * S') := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by ring
  · calc _ = (N : ℝ) ^ 4 * η ^ 8 * (S' * B') := by ring
      _ ≤ (N : ℝ) ^ 4 * η ^ 8 * (12 * χ ^ 4) := mul_le_mul_of_nonneg_left hu hK
      _ = _ := by ring

end Phi44Eps.Proofs.Bubble
