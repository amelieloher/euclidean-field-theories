module

public import SigmaModel.Proofs.Mob.TrialGradient.Gradient
public import SigmaModel.Proofs.Mob.TrialGradient.Cells

/-! Exact fine-cell energy identity in l.mob.trials/ii, L5535–L5539. -/

public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace SigmaModel.MobTrialGradientProof

noncomputable section

theorem gram_diag {X : Type} [Fintype X] {n : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (y : (X → Amb n) → Amb n) (q : Config X n) (i : Fin n) :
    mobGram t y q i i = (t * Fintype.card X) *
      ∑ a : X × Fin n, (mobJacobian y q i a) ^ 2 := by
  simp only [mobGram, mobDirectionAdjoint, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = (Real.sqrt (t * Fintype.card X)) ^ 2 * (mobJacobian y q i a)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (mul_nonneg ht (Nat.cast_nonneg _))]

theorem trial_direction_eq_sum {R n L J k : ℕ} [NeZero L] (hk : k ≤ J)
    (a : Site R R) (hR : L ^ J ≤ R) (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ)
    (scalar : ℝ) (c : Site R R → ℂ) :
    let s := L ^ k
    let d := L ^ (J-k)
    let hs := Nat.pow_pos (NeZero.pos L) (n := k)
    let hd := Nat.pow_pos (NeZero.pos L) (n := J-k)
    let hsD : s * d = L ^ J := by dsimp [s,d]; rw [← pow_add, Nat.add_sub_of_le hk]
    let e := (cellEquiv a hs hd (hsD ▸ hR)).trans
      (Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) hsD))
    let y := mobDirection (n := n) (L := L) ρ c₀ B k
    mobTrialDirection (L := L) ρ c₀ B k d scalar a (square a (L ^ J)) c =
      fun u => ∑ o : MobOffset d, ((scalar : ℂ) * (s : ℂ)^2 *
        mobProfileMean c (cellCorner (s := s) a o) s) *
        (firstCoord (y (cellRead e o u)) : ℂ) := by
  classical
  dsimp only
  funext u
  unfold mobTrialDirection
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  have hsD : L ^ k * L ^ (J - k) = L ^ J := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have he (x : MobOffset (L ^ k)) :
      (if h : mobSite (cellCorner (s := L ^ k) a o) x ∈ square a (L ^ J)
        then u ⟨_, h⟩ else 0) =
      cellRead ((cellEquiv a (Nat.pow_pos (NeZero.pos L))
        (Nat.pow_pos (NeZero.pos L)) (hsD ▸ hR)).trans
        (Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) hsD))) o u x := by
    have hm := cell_mem a (Nat.pow_pos (NeZero.pos L) (n := k))
      (show L ^ k * L ^ (J-k) ≤ R by rw [hsD]; exact hR) o x
    rw [hsD] at hm
    rw [dite_eq_left hm]
    change u _ = u _
    congr 1
    apply Subtype.ext
    have hcast {v v' : ℕ} (h : v = v') (x : square a v) :
        ((Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) h) x :
          square a v') : Site R R) = (x : Site R R) := by subst v'; rfl
    rw [Equiv.trans_apply, hcast hsD, cellEquiv_apply]
  have he' :
      (fun x : MobOffset (L ^ k) => if h : mobSite (cellCorner (s := L ^ k) a o) x ∈
        square a (L ^ J) then u ⟨_, h⟩ else 0) =
      cellRead ((cellEquiv a (Nat.pow_pos (NeZero.pos L))
        (Nat.pow_pos (NeZero.pos L)) (hsD ▸ hR)).trans
        (Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) hsD))) o u := funext he
  change (scalar : ℂ) * (((L ^ k : ℕ) : ℂ)^2 *
    mobProfileMean c (cellCorner (s := L ^ k) a o) (L ^ k) *
    (firstCoord (mobDirection (L := L) ρ c₀ B k
      (fun x => if h : mobSite (cellCorner (s := L ^ k) a o) x ∈
        square a (L ^ J) then u ⟨_,h⟩ else 0)) : ℂ)) = _
  rw [he']
  ring

theorem trial_gradient_energy {R n L J k : ℕ} [NeZero L] (hn : 0 < n) (hk : k ≤ J)
    (a : Site R R) (hR : L ^ J ≤ R) (ρ : ℝ → ℝ) (c₀ : ℝ) (B : ℕ → ℝ)
    (scalar t : ℝ) (ht : 0 < t) (c : Site R R → ℂ)
    (η : Config (Site R R) n) (ν : Measure (Config (square a (L ^ J)) n))
    [IsFiniteMeasure ν]
    (hy : ContDiff ℝ Bg.FiniteGap.SmoothOrder (mobDirection (n := n) (L := L) ρ c₀ B k)) :
    ‖mobTrialGradient ν
      (mobTrialDirection (L := L) ρ c₀ B k (L ^ (J-k)) scalar a (square a (L ^ J)) c)‖^2 =
      ∫ q, (scalar ^ 2 / t) * ∑ o : MobOffset (L ^ (J-k)),
        ((L ^ k : ℕ) : ℝ)^2 * ‖mobProfileMean c (cellCorner (s := L ^ k) a o) (L ^ k)‖^2 *
          mobGram t (mobDirection (L := L) ρ c₀ B k)
            (mobCellSpins (cellCorner (s := L ^ k) a o) (glue _ q η)) ⟨0,hn⟩ ⟨0,hn⟩ ∂ν := by
  classical
  have he := trial_direction_eq_sum (n := n) hk a hR ρ c₀ B scalar c
  dsimp only at he
  rw [he, gradient_norm_sq]
  · apply integral_congr_ae
    filter_upwards [] with q
    rw [disjoint_gradient_sum hn _ _ hy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [gram_diag t ht.le]
    have he' : (fun x : MobOffset (L ^ k) => q
        (((cellEquiv a (Nat.pow_pos (NeZero.pos L)) (Nat.pow_pos (NeZero.pos L))
          (by simpa [← pow_add, Nat.add_sub_of_le hk] using hR)).trans
            (Equiv.cast (congrArg (fun v : ℕ => ↥(square a v))
              (by rw [← pow_add, Nat.add_sub_of_le hk])))) (o,x))) =
        mobCellSpins (cellCorner (s := L ^ k) a o) (glue _ q η) := by
      funext x
      unfold mobCellSpins glue
      have hm := cell_mem a (Nat.pow_pos (NeZero.pos L) (n := k))
        (show L ^ k * L ^ (J-k) ≤ R by rwa [← pow_add, Nat.add_sub_of_le hk]) o x
      rw [← pow_add, Nat.add_sub_of_le hk] at hm
      rw [dite_eq_left hm]
      congr 1
      apply Subtype.ext
      have hc {v v' : ℕ} (h : v = v') (x : square a v) :
          ((Equiv.cast (congrArg (fun v : ℕ => ↥(square a v)) h) x :
            square a v') : Site R R) = (x : Site R R) := by subst v'; rfl
      rw [Equiv.trans_apply, hc (by rw [← pow_add, Nat.add_sub_of_le hk]), cellEquiv_apply]
    rw [he']
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [mul_pow, sq_abs]
    field_simp
  · apply ContDiff.sum
    intro o _
    have hc : ContDiff ℝ Bg.FiniteGap.SmoothOrder
        (fun v : Amb n => (firstCoord v : ℂ)) := by
      simp only [firstCoord, hn, dite_eq_left]
      exact Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨0,hn⟩ : Fin n)).contDiff
    apply contDiff_const.mul (hc.comp (hy.comp ?_))
    exact ContinuousLinearMap.contDiff _

end

end SigmaModel.MobTrialGradientProof
