module

public import SigmaModel.Proofs.FormCalc.TwoRotations.SmoothProducts
public import SigmaModel.Proofs.FormCalc.TwoRotations.ProductLaw
import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame

/-!
# Codifferentials of products on disjoint sites
The single-factor adjunction at L4836–L4840 and L5935–L5938.
-/

@[expose] public section

open SigmaModel.Bg.Codifferential

namespace SigmaModel.FormCalc.TwoRotations

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {𝕜 : Type} [RCLike 𝕜] {n p : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem restrict_frame_out' (s : κ → ι) (q : Config ι n) (c : ι × Fin n)
    (hc : c.1 ∉ Set.range s) : restrictCLM s (frame q c) = 0 := by
  classical
  ext x
  have hx : s x ≠ c.1 := fun h => hc ⟨x, h⟩
  simp [restrictCLM, frame, ambFrame, Pi.single_eq_of_ne hx]

omit [Fintype ι] [Fintype κ] in
private theorem restrict_frame_in' (s : κ → ι) (hs : Function.Injective s)
    (q : Config ι n) (c : κ × Fin n) :
    restrictCLM s (frame q (s c.1, c.2)) = frame (q ∘ s) c := by
  classical
  ext x
  by_cases hx : x = c.1
  · subst x
    simp [restrictCLM, frame, ambFrame, ambient]
  · have hx' : s x ≠ s c.1 := fun h => hx (hs h)
    simp [restrictCLM, frame, ambFrame, Pi.single_eq_of_ne hx, Pi.single_eq_of_ne hx']

theorem pull_coeff_zero {s : κ → ι} (hs : Function.Injective s) (a : Smooth 𝕜 κ n p)
    (I : Idx ι n p) (hI : ∃ k, (I k).1 ∉ Set.range s) :
    (pull s a).coeff I = 0 := by
  funext u
  rw [pull_coeff s hs, extendSlots_zero _ hI, Pi.zero_apply]

/-- Derivatives in the other region vanish, including when some component slots are outside. -/
theorem pull_deriv_out (s : κ → ι) (hs : Function.Injective s) (a : Smooth 𝕜 κ n p)
    (I : Idx ι n p) (q : Config ι n) (c : ι × Fin n) (hc : c.1 ∉ Set.range s) :
    fderiv ℝ ((pull s a).coeff I) (ambient q) (frame q c) = 0 := by
  classical
  by_cases hI : ∃ J, slotMap s J = I
  · obtain ⟨J, rfl⟩ := hI
    have he : (pull s a).coeff (slotMap s J) = a.coeff J ∘ restrictCLM s := by
      funext u
      rw [pull_coeff s hs, extendSlots_apply hs, Function.comp_apply, restrictCLM_apply]
    rw [he, fderiv_comp _ ((smooth_coeff a J).differentiable (by simp) _)
      (restrictCLM s).differentiableAt, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, restrict_frame_out' s q c hc, map_zero]
  · have hx : ∃ k, (I k).1 ∉ Set.range s := by
      by_contra! hx
      choose f hf using hx
      exact hI ⟨fun k => (f k, (I k).2), funext fun k => Prod.ext (hf k) rfl⟩
    rw [pull_coeff_zero hs a I hx, fderiv_zero]
    rfl

theorem pull_deriv_in (s : κ → ι) (hs : Function.Injective s) (a : Smooth 𝕜 κ n p)
    (I : Idx κ n p) (q : Config ι n) (c : κ × Fin n) :
    fderiv ℝ ((pull s a).coeff (slotMap s I)) (ambient q) (frame q (s c.1, c.2)) =
      fderiv ℝ (a.coeff I) (ambient (q ∘ s)) (frame (q ∘ s) c) := by
  have he : (pull s a).coeff (slotMap s I) = a.coeff I ∘ restrictCLM s := by
    funext u
    rw [pull_coeff s hs, extendSlots_apply hs, Function.comp_apply, restrictCLM_apply]
  rw [he, fderiv_comp _ ((smooth_coeff a I).differentiable (by simp) _)
    (restrictCLM s).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, restrict_frame_in' s hs q c]
  rfl

/-- The scalar summand in the codifferential at a specified coordinate. -/
noncomputable def deltaTerm (U : (ι → Amb n) → ℝ) (q : Config ι n) (c : ι × Fin n)
    (F : (ι → Amb n) → 𝕜) : 𝕜 :=
  (fderiv ℝ U (ambient q) (frame q c) : 𝕜) * F (ambient q) -
    fderiv ℝ F (ambient q) (frame q c)

omit [Fintype ι] in
private theorem deltaTerm_zero (U : (ι → Amb n) → ℝ) (q : Config ι n) (c : ι × Fin n) :
    deltaTerm U q c (0 : (ι → Amb n) → 𝕜) = 0 := by simp [deltaTerm]

private theorem deltaTerm_mul (U : (ι → Amb n) → ℝ) (q : Config ι n) (c : ι × Fin n)
    (F G : (ι → Amb n) → 𝕜) (hF : DifferentiableAt ℝ F (ambient q))
    (hG : DifferentiableAt ℝ G (ambient q)) :
    deltaTerm U q c (F * G) =
      deltaTerm U q c F * G (ambient q) -
        F (ambient q) * fderiv ℝ G (ambient q) (frame q c) := by
  simp only [deltaTerm, Pi.mul_apply, fderiv_mul hF hG, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

private theorem deltaTerm_sub (U : (ι → Amb n) → ℝ) (q : Config ι n) (c : ι × Fin n)
    (F G : (ι → Amb n) → 𝕜) (hF : DifferentiableAt ℝ F (ambient q))
    (hG : DifferentiableAt ℝ G (ambient q)) :
    deltaTerm U q c (F - G) = deltaTerm U q c F - deltaTerm U q c G := by
  simp only [deltaTerm, Pi.sub_apply, fderiv_sub hF hG, _root_.sub_apply]
  ring

private theorem deltaTerm_sum {J : Type} [Fintype J] (U : (ι → Amb n) → ℝ)
    (q : Config ι n) (c : ι × Fin n) (F : J → (ι → Amb n) → 𝕜)
    (hF : ∀ j, DifferentiableAt ℝ (F j) (ambient q)) :
    deltaTerm U q c (∑ j, F j) = ∑ j, deltaTerm U q c (F j) := by
  simp only [deltaTerm, Finset.sum_apply, fderiv_sum (fun j _ => hF j),
    _root_.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem deltaTerm_const_mul (U : (ι → Amb n) → ℝ) (q : Config ι n)
    (c : ι × Fin n) (z : 𝕜) (F : (ι → Amb n) → 𝕜)
    (hF : DifferentiableAt ℝ F (ambient q)) :
    deltaTerm U q c (fun u => z * F u) = z * deltaTerm U q c F := by
  simp only [deltaTerm, fderiv_const_mul hF, _root_.smul_apply, smul_eq_mul]
  ring

private theorem deltaTerm_pull_mul_head {s : κ → ι} {t : κ' → ι}
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t))
    (a : Smooth 𝕜 κ n p) {r : ℕ} (b : Smooth 𝕜 κ' n r)
    (I : Idx ι n p) (J : Idx ι n r)
    (U : (ι → Amb n) → ℝ) (q : Config ι n) (c : ι × Fin n)
    (hI : ∃ k, I k = c) :
    deltaTerm U q c ((pull s a).coeff I * (pull t b).coeff J) =
      deltaTerm U q c ((pull s a).coeff I) * (pull t b).coeff J (ambient q) := by
  rw [deltaTerm_mul _ _ _ _ _ ((smooth_coeff _ _).differentiable (by simp) _)
    ((smooth_coeff _ _).differentiable (by simp) _)]
  by_cases hc : c.1 ∈ Set.range t
  · obtain ⟨k, hk⟩ := hI
    have hn : (I k).1 ∉ Set.range s := by
      rw [hk]
      exact fun h => Set.disjoint_left.mp hd h hc
    have hzero := pull_coeff_zero hs a I ⟨k, hn⟩
    rw [hzero, Pi.zero_apply, zero_mul, sub_zero]
  · rw [pull_deriv_out t ht b J q c hc, mul_zero, sub_zero]

private theorem wedgeLeft_head (b : Smooth 𝕜 ι n 1) (a : Smooth 𝕜 ι n (p + 1))
    (I : Idx ι n (p + 1)) (c : ι × Fin n) (u : ι → Amb n) :
    (wedgeLeft b a).coeff (Fin.cons c I) u =
      b.coeff (fun _ => c) u * a.coeff I u -
        ∑ k : Fin (p + 1), (-1 : 𝕜) ^ (k : ℕ) * b.coeff (fun _ => I k) u *
          a.coeff (Fin.cons c (I ∘ k.succAbove)) u := by
  rw [wedgeLeft_coeff, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succAbove_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.val_succ, pow_succ, Fin.cons_comp_succ_succAbove]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring_nf
  rfl

/-- Codifferential product rule across independent factors, in coefficient form. -/
theorem wedge_pull_codiff {s : κ → ι} {t : κ' → ι}
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t))
    (a : Smooth 𝕜 κ n (p + 1)) (b : Smooth 𝕜 κ' n 1)
    (U : (ι → Amb n) → ℝ) (w : ι → ℝ) (q : Config ι n) (I : Idx ι n (p + 1)) :
    (wedgeLeft (pull t b) (pull s a)).codiff U w q I =
      (pull t b).codiff U w q default * (pull s a).val q I -
        ∑ k : Fin (p + 1), (-1 : 𝕜) ^ (k : ℕ) * (pull t b).val q (fun _ => I k) *
          (pull s a).codiff U w q (I ∘ k.succAbove) := by
  let A := pull s a
  let B := pull t b
  have he (c : ι × Fin n) :
      (wedgeLeft B A).coeff (Fin.cons c I) =
        B.coeff (fun _ => c) * A.coeff I -
        ∑ k : Fin (p + 1), fun u => (-1 : 𝕜) ^ (k : ℕ) * B.coeff (fun _ => I k) u *
          A.coeff (Fin.cons c (I ∘ k.succAbove)) u := by
    funext u
    rw [wedgeLeft_head, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
  have hdiff (c : ι × Fin n) :
      deltaTerm U q c ((wedgeLeft B A).coeff (Fin.cons c I)) =
        deltaTerm U q c (B.coeff (fun _ => c)) * A.coeff I (ambient q) -
        ∑ k : Fin (p + 1), (-1 : 𝕜) ^ (k : ℕ) * B.coeff (fun _ => I k) (ambient q) *
          deltaTerm U q c (A.coeff (Fin.cons c (I ∘ k.succAbove))) := by
    rw [he, deltaTerm_sub]
    · rw [deltaTerm_pull_mul_head ht hs hd.symm b a _ _ U q c ⟨0, rfl⟩,
        deltaTerm_sum]
      · congr 1
        apply Finset.sum_congr rfl
        intro k _
        have hterm : (fun u => (-1 : 𝕜) ^ (k : ℕ) * B.coeff (fun _ => I k) u *
            A.coeff (Fin.cons c (I ∘ k.succAbove)) u) =
            fun u => (-1 : 𝕜) ^ (k : ℕ) *
              (A.coeff (Fin.cons c (I ∘ k.succAbove)) *
                B.coeff (fun _ => I k)) u := by
          funext u
          simp only [Pi.mul_apply]
          ring
        rw [hterm, deltaTerm_const_mul, deltaTerm_pull_mul_head hs ht hd a b _ _ U q c
          ⟨0, rfl⟩]
        ring
        exact ((smooth_coeff _ _).differentiable (by simp) _).mul
          ((smooth_coeff _ _).differentiable (by simp) _)
      · intro k
        exact ((differentiableAt_const _).mul
          ((smooth_coeff _ _).differentiable (by simp) _)).mul
          ((smooth_coeff _ _).differentiable (by simp) _)
    · exact ((smooth_coeff _ _).differentiable (by simp) _).mul
        ((smooth_coeff _ _).differentiable (by simp) _)
    · exact DifferentiableAt.sum fun k _ => ((differentiableAt_const _).mul
        ((smooth_coeff _ _).differentiable (by simp) _)).mul
        ((smooth_coeff _ _).differentiable (by simp) _)
  change (∑ c : ι × Fin n, (w c.1 : 𝕜) *
      deltaTerm U q c ((wedgeLeft B A).coeff (Fin.cons c I))) = _
  simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have hzero (c : ι × Fin n) : (fun _ : Fin 1 => c) = Fin.cons c default :=
    funext fun k => by fin_cases k; rfl
  simp_rw [hzero, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Smooth.codiff, Smooth.val, deltaTerm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem split_potential_deriv {s : κ → ι} {t : κ' → ι}
    (hs : Function.Injective s) (hd : Disjoint (Set.range s) (Set.range t))
    (U : (κ → Amb n) → ℝ) (U' : (κ' → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (hU' : ContDiff ℝ (↑(⊤ : ℕ∞)) U')
    (q : Config ι n) (c : κ × Fin n) :
    fderiv ℝ (fun u : ι → Amb n => U (u ∘ s) + U' (u ∘ t))
      (ambient q) (frame q (s c.1, c.2)) =
      fderiv ℝ U (ambient (q ∘ s)) (frame (q ∘ s) c) := by
  change fderiv ℝ ((U ∘ restrictCLM s) + (U' ∘ restrictCLM t))
    (ambient q) (frame q (s c.1, c.2)) = _
  rw [fderiv_add ((hU.differentiable (by simp)).comp (restrictCLM s).differentiable _)
    ((hU'.differentiable (by simp)).comp (restrictCLM t).differentiable _)]
  rw [fderiv_comp _ (hU.differentiable (by simp) _) (restrictCLM s).differentiableAt,
    fderiv_comp _ (hU'.differentiable (by simp) _) (restrictCLM t).differentiableAt]
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv,
    restrict_frame_in' s hs q c, restrict_frame_out' t q (s c.1, c.2)
      (fun h => Set.disjoint_left.mp hd ⟨c.1, rfl⟩ h), map_zero, add_zero]
  rfl

/-- The codifferential of a form pulled back from a factor has the same factor coefficients. -/
theorem pull_codiff {s : κ → ι} {t : κ' → ι}
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hc : IsCompl (Set.range s) (Set.range t))
    (U : (κ → Amb n) → ℝ) (U' : (κ' → Amb n) → ℝ)
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (hU' : ContDiff ℝ (↑(⊤ : ℕ∞)) U')
    (a : Smooth 𝕜 κ n (p + 1)) (v : ℝ) (q : Config ι n) (I : Idx ι n p) :
    (pull s a).codiff (fun u => U (u ∘ s) + U' (u ∘ t)) (fun _ => v) q I =
      extendSlots s (a.codiff U (fun _ => v) (q ∘ s)) I := by
  classical
  let P : (ι → Amb n) → ℝ := fun u => U (u ∘ s) + U' (u ∘ t)
  change (∑ c : ι × Fin n, (v : 𝕜) * deltaTerm P q c
    ((pull s a).coeff (Fin.cons c I))) = _
  by_cases hI : ∃ J, slotMap s J = I
  · obtain ⟨J, rfl⟩ := hI
    rw [extendSlots_apply hs, sum_slots s t hs ht hc]
    have hcons (c : κ × Fin n) :
        Fin.cons (s c.1, c.2) (slotMap s J) = slotMap s (Fin.cons c J) := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k <;> rfl
    have hzero (c : κ' × Fin n) :
        (pull s a).coeff (Fin.cons (t c.1, c.2) (slotMap s J)) = 0 :=
      pull_coeff_zero hs a _ ⟨0, fun h => Set.disjoint_left.mp hc.disjoint h ⟨c.1, rfl⟩⟩
    simp_rw [hzero, deltaTerm_zero, mul_zero, Finset.sum_const_zero, add_zero, hcons]
    unfold Smooth.codiff
    apply Finset.sum_congr rfl
    intro c _
    rw [deltaTerm, pull_deriv_in s hs, pull_coeff s hs, extendSlots_apply hs,
      split_potential_deriv hs hc.disjoint U U' hU hU' q c]
    rfl
  · have hx : ∃ k, (I k).1 ∉ Set.range s := by
      by_contra! hx
      choose f hf using hx
      exact hI ⟨fun k => (f k, (I k).2), funext fun k => Prod.ext (hf k) rfl⟩
    rw [extendSlots_zero _ hx]
    obtain ⟨k, hk⟩ := hx
    have he (c : ι × Fin n) : (pull s a).coeff (Fin.cons c I) = 0 :=
      pull_coeff_zero hs a _ ⟨k.succ, by simpa only [Fin.cons_succ] using hk⟩
    simp_rw [he, deltaTerm_zero, mul_zero, Finset.sum_const_zero]

/-- A scalar from other sites commutes with the codifferential on a form. -/
theorem scalar_pull_codiff {s : κ → ι} {t : κ' → ι}
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : Disjoint (Set.range s) (Set.range t))
    (a : Smooth 𝕜 κ n (p + 1)) (b : Smooth 𝕜 κ' n 0)
    (U : (ι → Amb n) → ℝ) (w : ι → ℝ) (q : Config ι n) (I : Idx ι n p) :
    (scalarProduct (pull s a) (pull t b)).codiff U w q I =
      (pull t b).val q default * (pull s a).codiff U w q I := by
  let B := pull t b
  let A := pull s a
  have he (c : ι × Fin n) :
      (scalarProduct A B).coeff (Fin.cons c I) = A.coeff (Fin.cons c I) * B.coeff default := by
    funext u
    rw [scalarProduct_coeff, Pi.mul_apply, mul_comm]
  change (∑ c : ι × Fin n, (w c.1 : 𝕜) * deltaTerm U q c
    ((scalarProduct A B).coeff (Fin.cons c I))) = _
  have h (c : ι × Fin n) := deltaTerm_pull_mul_head hs ht hd a b
    (Fin.cons c I) default U q c ⟨0, rfl⟩
  simp_rw [he]
  dsimp only [A, B]
  simp_rw [h, ← mul_assoc, ← Finset.sum_mul]
  rw [mul_comm]
  rfl

end SigmaModel.FormCalc.TwoRotations
