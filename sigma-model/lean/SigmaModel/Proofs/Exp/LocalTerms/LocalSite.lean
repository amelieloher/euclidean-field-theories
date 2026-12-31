module

public import SigmaModel.Proofs.Exp.LocalTerms.Supports
public import SigmaModel.Proofs.Exp.LocalTerms.Jacobian
public import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-! # Site norm of local exponents (L1592–L1596). Only the empty raw block set contributes. -/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Classical
open ObsLoads SquareNormal

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

omit [AddCommGroup G'] in
theorem cast_jet {r : ℕ} {u N : ℝ} {f : Config G' n → ℝ} {V : Config G' n}
    (h : JetAt r u f V N) : JetAt r u (fun v => (f v : 𝕜)) V N := by
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  refine ⟨fun m A => L.contDiff.contDiffAt.comp 0 (h.1 m A), ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m (L ∘ F) 0 _‖ ≤ N
  rw [L.iteratedFDeriv_comp_left ((h.1 m A).of_le (by exact_mod_cast hm)) le_rfl]
  simpa [L] using h.2 m hm A hA

theorem local_support (o : G') :
    X.supp (.term .loc o ∅ 0) = wide X.g X.T' X.M 20 {o} := by
  simp [StepOn.supp, StepOn.place, StepLabel.IsMark]

theorem local_site_bound (hg : X.g.IsLawful) (hM' : 1 ≤ X.M')
    (hMM' : X.M ≤ 2 * X.M') {r : ℕ} (hr : r ≤ 8) {N t : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ t)
    (h : ∀ s o, X.supp (.term .loc o ∅ 0) ⊆ s.B →
      X.IsGood s (X.supp (.term .loc o ∅ 0)) →
      X.IsSmall s (wide X.g X.T' X.M 10 {o}) →
        JetAt 8 X.u' (fun V => X.locExp {s with V := V} o) s.V N) :
    X.KindLe r .loc t (Real.exp (t * (meshCost 206 + 206 + 1 : ℕ)) *
      ((2 * (206 * X.M') + 1 : ℕ) : ℝ) ^ 2 * N) := by
  let w (_ : G') (P : Finset G') := if P = ∅ then N else 0
  refine ⟨w, ⟨fun o P => by dsimp [w]; split <;> simp_all, ?_, ?_, ?_⟩, ?_⟩
  · intro o P hn
    have hP : P = ∅ := by by_contra he; exact hn (by simp [w, he])
    subst P
    rw [local_support X]
    have he : ({o, o} : Finset G') = {o} := by simp
    rw [← he]
    exact connected_wide_pair o o (by simp [graphDist_self]) X.M 20 (by norm_num)
  · intro s o P hB hg' hs
    by_cases hP : P = ∅
    · subst P
      have hs' : X.IsSmall s (wide X.g X.T' X.M 10 {o}) := by simpa [StepOn.place] using hs
      have hJ := jet_value (h s o hB hg' hs')
      simpa [StepOn.expo, w] using hJ
    · simp [StepOn.expo, w, hP]
  · intro s o P hB hg' hs _
    by_cases hP : P = ∅
    · subst P
      have hs' : X.IsSmall s (wide X.g X.T' X.M 10 {o}) := by simpa [StepOn.place] using hs
      have hJ := cast_jet (𝕜 := 𝕜) (h s o hB hg' hs')
      refine ⟨fun m A => ?_, fun m hm A hA => ?_⟩
      · simpa [StepOn.expo] using (hJ.1 m A).of_le (by exact_mod_cast hr)
      · simpa [StepOn.expo, w] using hJ.2 m (hm.trans hr) A hA
    · simpa [StepOn.expo, w, hP] using jet_const (G := G') (r := r) (u := X.u') (V := s.V) (0 : 𝕜)
  · intro y Y hY
    let S := Y.filter (fun p => p.2 = ∅)
    have hS : S.card ≤ (2 * (206 * X.M') + 1) ^ 2 := by
      have hi : (S.image Prod.fst).card = S.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb he
        exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      rw [← hi]
      refine (Finset.card_le_card (t := graphBox X.T' y (206 * X.M')) ?_).trans
        (graphBox_card X.T' y _)
      intro o ho
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
      have hP := (Finset.mem_filter.mp hp).2
      have hh := hY p (Finset.mem_filter.mp hp).1
      change y ∈ X.supp (.term .loc p.1 p.2 0) at hh
      rw [hP, local_support X] at hh
      obtain ⟨x, hx, hd⟩ := wide_near hg hM' hMM' (by norm_num) (by norm_num) hh
      rw [Finset.mem_singleton.mp hx] at hd
      exact mem_graphBox X.T' (by rwa [graphDist_symm])
    have hload (o : G') : X.T'.load X.M' (X.supp (.term .loc o ∅ 0)) ≤
        meshCost 206 + 206 + 1 := by
      rw [local_support X]
      have h := load_le_of_centres X.T' 206 X.M' hM' (wide X.g X.T' X.M 20 {o})
        (fun _ => o) 0 (fun _ => by simp [graphDist_self])
      apply (h ?_).trans (by simp)
      intro x hx
      obtain ⟨z, hz, hd⟩ := wide_near hg hM' hMM' (by norm_num) (by norm_num) hx
      exact ⟨0, le_rfl, (Finset.mem_singleton.mp hz) ▸ hd⟩
    calc
      _ = ∑ p ∈ S, Real.exp (t * X.T'.load X.M' (X.supp (.term .loc p.1 p.2 0))) * N := by
        dsimp [w, S]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split <;> simp_all
      _ ≤ ∑ _p ∈ S, Real.exp (t * (meshCost 206 + 206 + 1 : ℕ)) * N := by
        apply Finset.sum_le_sum
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
        gcongr
        exact_mod_cast hload p.1
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hh : (S.card : ℝ) ≤ ((2 * (206 * X.M') + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hS
        calc
          _ ≤ ((2 * (206 * X.M') + 1 : ℕ) : ℝ) ^ 2 *
              (Real.exp (t * (meshCost 206 + 206 + 1 : ℕ)) * N) :=
            mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by ring

end SigmaModel.ExpLocalTerms
