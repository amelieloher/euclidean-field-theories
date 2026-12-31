module

public import SigmaModel.Proofs.Cluster.Selection.CornerGeometry
public import SigmaModel.Statements.Cluster.Expansion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
`ScreenIncrement` at L6169. The telescoping and locality arguments come from the same
repository's earlier development.
-/

public section

namespace SigmaModel

private theorem sum_prefix_differences {V : Type*} [Fintype V] [DecidableEq V]
    (e : V ≃ Fin (Fintype.card V)) (F : ScreenLabels V → ℝ) (g : ScreenLabels V) :
    ∑ v, (F (Function.update (screenPrefix e v g) v (g v)) - F (screenPrefix e v g)) =
      F g - F 0 := by
  let N := Fintype.card V
  let G : ℕ → ℝ := fun j => F fun x => if (e x : ℕ) < j then g x else 0
  have h1 : ∀ v, F (Function.update (screenPrefix e v g) v (g v)) - F (screenPrefix e v g) =
      G ((e v : ℕ) + 1) - G (e v) := by
    intro v
    congr 2
    funext x
    by_cases hx : x = v
    · subst hx
      simp
    · have hne : (e x : ℕ) ≠ e v := fun h => hx (e.injective (Fin.ext h))
      simp only [Function.update_of_ne hx, screenPrefix, Fin.lt_def]
      have : (e x : ℕ) < e v ↔ (e x : ℕ) < e v + 1 := by omega
      simp [this]
  calc
    _ = ∑ v, (G ((e v : ℕ) + 1) - G (e v)) := Finset.sum_congr rfl fun v _ => h1 v
    _ = ∑ i : Fin N, (G ((i : ℕ) + 1) - G i) :=
      Equiv.sum_comp e fun i : Fin N => G ((i : ℕ) + 1) - G i
    _ = ∑ i ∈ Finset.range N, (G (i + 1) - G i) :=
      Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G i) N
    _ = G N - G 0 := Finset.sum_range_sub G N
    _ = F g - F 0 := by
      simp only [G]
      congr 2
      · funext x
        split
        · rfl
        · rename_i hx
          exact (hx (e x).isLt).elim

theorem ScreenIncrement.proof : ScreenIncrement.Stmt := by
  classical
  intro a b _ _ _ _ e F hs ⟨C, f, hF, hf⟩ W
  have hterm : ∀ v g, W v g = (∑ k : ZMod 4,
    (F (Function.update (screenPrefix e v (screenShift k g)) v (k + g v)) -
      F (screenPrefix e v (screenShift k g)))) / 4 := fun v g => rfl
  refine ⟨fun g => ?_, fun v k g => ?_, fun v g h hgh => ?_, fun v ε h0 hb g => ?_⟩
  · simp only [hterm]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k : ZMod 4,
        ∑ v, (F (Function.update (screenPrefix e v (screenShift k g)) v (k + g v)) -
          F (screenPrefix e v (screenShift k g))) = F g - F 0 := fun k => by
      simpa only [screenShift, hs] using sum_prefix_differences e F (screenShift k g)
    rw [Finset.sum_congr rfl fun k _ => this k]
    simp [ZMod.card]
    ring
  · simp only [hterm]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun k' => ?_
    have : screenShift k' (screenShift k g) = screenShift (k' + k) g := by
      funext x; simp [screenShift, add_assoc]
    simp [this, screenShift, add_assoc]
  · simp only [hterm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : v ∈ screenCorners z
    · have hin : ∀ x ∈ screenCorners z, g x = h x := fun x hx =>
        hgh x (ScreenSelection.corner_mem_unitBall hz hx)
      have hv := hin v hz
      congr 1
      · refine hf z _ _ fun x hx => ?_
        by_cases hxv : x = v
        · subst hxv; simp [hv]
        · simp [Function.update_of_ne hxv, screenPrefix, screenShift, hin x hx]
      · exact hf z _ _ fun x hx => by simp [screenPrefix, screenShift, hin x hx]
    · have hne : ∀ x ∈ screenCorners z, x ≠ v := fun x hx h => hz (h ▸ hx)
      have h1 := hf z (Function.update (screenPrefix e v (screenShift k g)) v (k + g v))
        (screenPrefix e v (screenShift k g)) fun x hx => Function.update_of_ne (hne x hx) _ _
      have h2 := hf z (Function.update (screenPrefix e v (screenShift k h)) v (k + h v))
        (screenPrefix e v (screenShift k h)) fun x hx => Function.update_of_ne (hne x hx) _ _
      rw [h1, h2]; simp
  · rw [hterm, abs_div, div_le_iff₀ (by norm_num)]
    have hstep : ∀ k : ZMod 4,
        |F (Function.update (screenPrefix e v (screenShift k g)) v (k + g v)) -
          F (screenPrefix e v (screenShift k g))| ≤ ε := fun k => by
      by_contra hc
      exact hb ⟨_, _, fun x hx => Function.update_of_ne hx _ _, not_le.mp hc⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ ε fun k _ => hstep k).trans ?_)
    simp [ZMod.card]
    linarith

end SigmaModel
