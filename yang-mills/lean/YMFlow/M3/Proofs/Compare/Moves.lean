module

public import YMFlow.M3.Proofs.Compare.CutL

/-!
# l.compare: exchange of the vertices, of the lines and of the cells (B:300, B:739)

The sum `Two` does not depend on the slot in the cell (`two_move`, `two_move_w`), the cubic graph is symmetric in its lines (`cub_perm`), and
the ghost graph is invariant under the exchange of its vertices together with the two ghost lines (`gh_ref`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ} {X : Lie N}

theorem winv_w1 : WInv b (w1 (ι := I6)) := fun _ _ => rfl

theorem winv_wL (hb : 0 < b) (ψ : (Dir → ℝ) → ℝ) : WInv b (wL b ψ) := fun u s => by
  unfold wL
  rw [(sok_jointSite hb).pos, (sok_jointSite hb).pos, add_sub_add_right_eq_sub]

theorem winv_wC (hb : 0 < b) (ψ : (Dir → ℝ) → ℝ) : WInv b (wC b ψ) := fun u s => by
  unfold wC
  simp only [(sok_jointSite hb).pos]
  refine congrArg ψ ?_
  module

/-- The three lines are covariant. -/
theorem cv_L3' {L₀ L₁ L₂ : TKer N JSite JSite} (h₀ : Cv X (jointSiteSites b) (lin L₀)) (h₁ : Cv X (jointSiteSites b) (lin L₁))
    (h₂ : Cv X (jointSiteSites b) (lin L₂)) : Cv X (jointSiteSites b) (L3 L₀ L₁ L₂) := by
  let e : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ I6 :=
    Equiv.ofBijective (Sum.elim (Sum.elim ![.inl 0, .inr 0] ![.inl 1, .inr 1]) ![.inl 2, .inr 2]) (by decide)
  have h := (h₀.prod h₁ (Equiv.refl _)).prod h₂ e
  refine Eq.mp (congrArg (Cv X (jointSiteSites b)) (funext fun s => ?_)) h
  rw [← vec2 fun r => s (e (.inr r)), ← vec2 fun r => s (e (.inl ((Equiv.refl _) (.inl r)))), ← vec2 fun r => s (e (.inl ((Equiv.refl _) (.inr r))))]
  rfl

section Move

variable (hb : 0 < b) {V V' : (Fin 3 → JSlot N) → T3} (hV : VOk X (jointSiteSites b) fun _ : Unit => V)
  (hV' : VOk X (jointSiteSites b) fun _ : Unit => V') {L₀ L₁ L₂ : TKer N JSite JSite}
  (h₀ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₀)
  (h₁ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₁)
  (h₂ : KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => L₂)

include hb hV hV' h₀ h₁ h₂

theorem smC_line (a : Fin 3) (ha : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => lin (![L₀, L₁, L₂] a)) (r : I6) :
    SmC b r w1 fun s => V22 V V' s * L3 L₀ L₁ L₂ s :=
  sm_two_line hb (du_of_vok hV (sok_jointSite hb) (finCell_jointSite hb)) (du_of_vok hV' (sok_jointSite hb) (finCell_jointSite hb)) h₀ h₁ h₂
    (w := w1) (M := 1) (fun _ => (abs_one).le) a ha r

/-- **The cell may be moved** in a graph with a decaying line. -/
theorem two_move (c₀ : Cv X (jointSiteSites b) (lin L₀)) (c₁ : Cv X (jointSiteSites b) (lin L₁)) (c₂ : Cv X (jointSiteSites b) (lin L₂))
    (a : Fin 3) (ha : DU (jointSiteSites b) (fun _ : Unit => 1) fun _ => lin (![L₀, L₁, L₂] a)) (r r' : I6) :
    Two b V V' r w1 L₀ L₁ L₂ = Two b V V' r' w1 L₀ L₁ L₂ :=
  cell_move hb (cv_V22 (cv_of_vok hV ()) (cv_of_vok hV' ())) (cv_L3' c₀ c₁ c₂) winv_w1 r r' fun r => smC_line hb hV hV' h₀ h₁ h₂ a ha r

theorem smC_w (a : Fin 3) {w : (I6 → JSite) → ℝ} {ρ : ℝ} (hM : ∀ s, |w s| ≤ 1)
    (hw : ∀ s : I6 → JSlot N, w (fun r => (s r).1) ≠ 0 → lk b a s ≤ ρ) (r : I6) :
    SmC b r w fun s => V22 V V' s * L3 L₀ L₁ L₂ s :=
  sm_two_w hb (du_of_vok hV (sok_jointSite hb) (finCell_jointSite hb)) (du_of_vok hV' (sok_jointSite hb) (finCell_jointSite hb)) h₀ h₁ h₂ hM a hw r

/-- **The cell may be moved** in a graph with a weight of bounded range. -/
theorem two_move_w (a : Fin 3) {w : (I6 → JSite) → ℝ} {ρ : ℝ} (hM : ∀ s, |w s| ≤ 1)
    (hw : ∀ s : I6 → JSlot N, w (fun r => (s r).1) ≠ 0 → lk b a s ≤ ρ)
    (hi : WInv b w) (c₀ : Cv X (jointSiteSites b) (lin L₀)) (c₁ : Cv X (jointSiteSites b) (lin L₁)) (c₂ : Cv X (jointSiteSites b) (lin L₂)) (r r' : I6) :
    Two b V V' r w L₀ L₁ L₂ = Two b V V' r' w L₀ L₁ L₂ :=
  cell_move hb (cv_V22 (cv_of_vok hV ()) (cv_of_vok hV' ())) (cv_L3' c₀ c₁ c₂) hi r r' fun r => smC_w hb hV hV' h₀ h₁ h₂ a hM hw r

end Move

/-- **The ghost graph under the exchange of its vertices.** -/
theorem gh_ref (a : I6) (w : (I6 → JSite) → ℝ) (A B C : TKer N JSite JSite) :
    Two b (gV1 b X) (gV2 b X) (a.map (Equiv.swap 1 2) (Equiv.swap 1 2)) w A B C =
      Two b (gV1 b X) (gV2 b X) a.swap (fun s => w fun r => s (r.map (Equiv.swap 1 2) (Equiv.swap 1 2)).swap) A.adj C.adj B.adj := by
  have h := two_perm (N := N) (b := b) (Equiv.swap 1 2) (gV1 b X) (gV2 b X) a w ![A, B, C]
  refine h.trans ((two_swap _ _ _ _ _ _ _).trans ?_)
  rfl

/-- **The cubic graph is symmetric in its lines.** -/
theorem cub_perm {V : (Fin 3 → JSlot N) → T3} (hV : ∀ (σ : Equiv.Perm (Fin 3)) c, V (fun r => c (σ r)) = V c) (σ : Equiv.Perm (Fin 3)) (a : I6)
    (w : (I6 → JSite) → ℝ) (L : Fin 3 → TKer N JSite JSite) :
    Two b V V (a.map σ σ) w (L 0) (L 1) (L 2) = Two b V V a (fun s => w fun r => s (r.map σ.symm σ.symm)) (L (σ 0)) (L (σ 1)) (L (σ 2)) := by
  rw [two_perm σ V V a w L]
  have e : (fun c : Fin 3 → JSlot N => V fun r => c (σ.symm r)) = V := funext fun c => hV σ.symm c
  rw [e]

theorem wC_perm (ψ : (Dir → ℝ) → ℝ) (σ : Equiv.Perm (Fin 3)) : (fun s : I6 → JSite => wC b ψ fun r => s (r.map σ σ)) = wC b ψ := by
  funext s
  have h : ∀ f : Fin 3 → Dir → ℝ, f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := fun f => by
    rw [← Fin.sum_univ_three fun r => f (σ r), ← Fin.sum_univ_three f, Equiv.sum_comp]
  unfold wC
  refine congrArg ψ (congrArg₂ (fun p q => (1 / 3 : ℝ) • p - (1 / 3 : ℝ) • q) ?_ ?_)
  · exact h fun r => (jointSiteSites b).pos (s (.inl r))
  · exact h fun r => (jointSiteSites b).pos (s (.inr r))

end YMFlow.M3.Proofs.Compare
