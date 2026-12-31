module

public import SigmaModel.Proofs.Mob.RadialReduction.TupleTransport
public import SigmaModel.Proofs.Mob.RadialReduction.PeriodSteps

/-! L5192–L5240. Tuple transport on actual ordinary-grid averaging squares. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped Matrix ENNReal NNReal

private theorem change_group_state {d n r r' : ℕ} {B : ℝ}
    {o o' : Fin d → Lattice} (ho : o = o') (hr : r = r')
    (F : GroupState Finset.univ o r n B) :
    ∃ G : GroupState (Finset.univ : Finset (Fin d)) o' r' n B,
      ∀ q J, groupProduct G q J = groupProduct F q J := by
  subst o' r'
  exact ⟨F,fun _ _ => rfl⟩

private theorem history_read_eq {n k u v : ℕ} {X : TorusChain}
    (q : X.LocHistory k n) (_hu : u ≤ k) (hv : v ≤ k) (h : u = v)
    (x y : Lattice) (hxy : x = y) :
    (q ⟨u,by omega⟩ ((X.per u).proj x) : Amb n) =
    (q ⟨v,by omega⟩ ((X.per v).proj y) : Amb n) := by
  subst v y
  rfl

open Classical in
/-- A tuple of reference factors becomes one canonical output test, with the
same error budget over all the terminal averaging periods. -/
theorem transport_on_periods (p : ℝ≥0) (hp : 2 ≤ p) (d : ℕ) :
    ∃ C₀ > (0:ℝ), ∀ {n L start m c : ℕ} [NeZero L] (_hd : 0 < d) (_hn : 3 ≤ n)
      (φ : ℝ → ℝ) (_hL : 24576 ≤ L) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
      (B U E Q₁ Cd acc T : ℝ) (R : ℕ) (periods : Set TuplePeriod),
      let j := start+m+c
      ∀ (_h : TupleTransportBounds n L d j φ b β Ag p B U E Q₁ Cd acc T R
          (Finset.Ico start j) periods),
      24^d ≤ c →
      ∀ (o₀ : Fin d → Lattice) (y : Lattice),
      let o := fun i a => ancestor (fun _ => ordinaryGrid φ L) 0 (o₀ a) i
      let o' := fun i => ancestor (fun _ => ordinaryGrid φ L) 0 y i
      (∀ a, o m a = y) → o' c = 0 →
      (∀ i ≤ m, ∀ a, o i a ∈ spinWindow 0 (L^(j-(start+i)))) →
      (∀ i ≤ c, o' i ∈ spinWindow 0 (L^(j-(start+m+i)))) →
      ∀ (F : ∀ a : Fin d, LocalTest (spinWindow (o₀ a) (spinRadius 1 (b start))) n 1 1 B)
        (e : ℝ), 0 ≤ e →
      (∀ t ∈ periods, C₀*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
        Real.sqrt t.cells.card + (d:ℝ)*E) ≤ e) →
      ∃ G : LocalTest (spinWindow 0 (spinRadius 1 (b j))) n d 1 ((d:ℝ)*B),
        ∀ (t : TuplePeriod) (_ht : t ∈ periods) (hj : j ≤ t.k) (J : Fin d → Fin n),
          SpinLpLe (t.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.k) p
            (fun q => (t.cells.card:ℝ)⁻¹ * ∑ x ∈ t.cells,
              ((∏ a : Fin d, (F a).test (fun v => q ⟨start,by omega⟩
                ((t.X.per start).proj (tupleShift φ L j start x+v.1))) (fun _ => J a)) -
              G.test (fun v => q ⟨j,by omega⟩ ((t.X.per j).proj (x+v.1))) J)) ((m+c:ℝ)*e) := by
  classical
  obtain ⟨Cg,hCg,hgroup⟩ := group_step_on_periods p hp d
  obtain ⟨Cs,hCs,hsingle⟩ := single_step_on_periods p hp
  refine ⟨max Cg Cs,hCg.trans_le (le_max_left _ _),?_⟩
  intro n L start m c _ hd hn φ hL b β Ag B U E Q₁ Cd acc T R periods
    j h hc o₀ y o o' hcentre hterminal ho ho' F e he hRate
  let r := fun i => spinRadius 1 (b (start+i))
  let r' := fun i => spinRadius (reducedMultiplier (24^d) i) (b (start+m+i))
  let P := {t : TuplePeriod // t ∈ periods}
  let Ω := fun t : P => t.1.X.LocHistory t.1.k n
  let μ := fun t : P => t.1.X.locHistoryLaw (n := n) (fun _ => ordinaryGrid φ L) b β t.1.k
  let f := fun (t : P) (i : ℕ) (q : Ω t) (x : Lattice) =>
    if hi : start+i ≤ t.1.k then
      (q ⟨start+i,by omega⟩ ((t.1.X.per (start+i)).proj x) : Amb n) else 0
  let V := fun t : P => t.1.cells
  let z := fun i => tupleShift φ L j (start+i)
  have hL' : 0 < L := by omega
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hB := h.B_nonneg
  have hU0 := h.U_nonneg
  have hE := h.E_nonneg
  have hQ := h.Q_nonneg
  have hgroup' (i : ℕ) (hi : i < m)
      (A : GroupState (Finset.univ : Finset (Fin d)) (o i) (r i) n B) :
      ∃ A' : GroupState (Finset.univ : Finset (Fin d)) (o (i+1)) (r (i+1)) n B,
        ∀ t J, SpinLpLe (μ t) p
          (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
            (groupProduct A (fun y => f t i q (z i x+y)) J -
              groupProduct A' (fun y => f t (i+1) q (z (i+1) x+y)) J)) e := by
    let u := start+i
    have hu : u ∈ Finset.Ico start j := Finset.mem_Ico.mpr (by dsimp [u,j]; omega)
    obtain ⟨huj,hbu,hbu',hbB,hratio⟩ := h.strength u hu
    obtain ⟨G,hG⟩ := hgroup (n := n) (L := L) (u := u) (j := j)
      hn φ hL b β Ag B U E Q₁ Cd acc T R _ periods h hu (o i) (ho i hi.le) A
    obtain ⟨G',hGread⟩ := change_group_state (o' := o (i+1)) (r' := r (i+1)) rfl rfl G
    refine ⟨G',fun t J => ?_⟩
    have hk := (h.compatible t.1 t.2).1
    have hi₀ : start+i ≤ t.1.k := by dsimp [j] at hk; omega
    have hi₁ : start+(i+1) ≤ t.1.k := by dsimp [j] at hk; omega
    have hh := hG t.1 t.2 (huj.trans_le hk) J
    have he' : Cg*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
        Real.sqrt t.1.cells.card + (d:ℝ)*E) ≤ e :=
      (mul_le_mul_of_nonneg_right (le_max_left Cg Cs) (by positivity)).trans (hRate t.1 t.2)
    have hh' : SpinLpLe _ p _ e := ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal he')⟩
    convert hh' using 1
    funext q
    apply congrArg (fun v : ℝ => ((V t).card:ℝ)⁻¹*v)
    apply Finset.sum_congr rfl
    intro x hx
    rw [hGread]
    have hread : (fun y => f t i q (z i x+y)) =
        (fun y => (q ⟨u,by omega⟩ ((t.1.X.per u).proj (tupleShift φ L j u x+y)) : Amb n)) := by
      funext y
      dsimp only [f,z,u]
      rw [dite_eq_left hi₀]
    rw [hread]
    have hread' : (fun y => f t (i+1) q (z (i+1) x+y)) =
        (fun y => (q ⟨u+1,by omega⟩ ((t.1.X.per (u+1)).proj (z (i+1) x+y)) : Amb n)) := by
      funext y
      dsimp only [f]
      rw [dite_eq_left hi₁]
      exact history_read_eq q hi₁ (by omega) (by dsimp [u]; omega) _ _ rfl
    rw [hread']
    have hz : z (i+1) x = tupleShift φ L j (u+1) x := by
      dsimp [z,u]
      rw [Nat.add_assoc]
    rw [hz]
    rfl
  have hsingle' (i : ℕ) (hi : i < c)
      (A : LocalTest (spinWindow (o' i) (r' i)) n d 1 ((d:ℝ)*B)) :
      ∃ A' : LocalTest (spinWindow (o' (i+1)) (r' (i+1))) n d 1 ((d:ℝ)*B),
        ∀ t J, SpinLpLe (μ t) p
          (fun q => ((V t).card:ℝ)⁻¹ * ∑ x ∈ V t,
            (A.test (fun y => f t (m+i) q (z (m+i) x+y.1)) J -
              A'.test (fun y => f t (m+(i+1)) q (z (m+(i+1)) x+y.1)) J)) e := by
    let u := start+m+i
    let a := reducedMultiplier (24^d) i
    have hu : u ∈ Finset.Ico start j := Finset.mem_Ico.mpr (by dsimp [u,j]; omega)
    obtain ⟨huj,hbu,hbu',hbB,hratio⟩ := h.strength u hu
    have ha₀ : 1 ≤ (24:ℕ)^d := by have := pow_pos (by decide : 0 < (24:ℕ)) d; omega
    have ha : 1 ≤ a := reducedMultiplier_pos ha₀ i
    have haa : a ≤ 24^d := reducedMultiplier_le i
    obtain ⟨G,hG⟩ := hsingle (n := n) (L := L) (u := u) (j := j) (d := d) (a := a)
      hn hd ha haa φ b β Ag B U E Q₁ Cd acc T R _ periods h hu (o' i) (ho' i hi.le) A
    have hr' : r' (i+1) = spinOutputRadius a (b (u+1)) := reducedMultiplier_radius _ _ _
    have hS : spinWindow (o' (i+1)) (spinOutputRadius a (b (u+1))) =
        spinWindow (o' (i+1)) (r' (i+1)) := by rw [hr']
    obtain ⟨G',hread⟩ := change_local_window hS rfl G
    refine ⟨G',fun t J => ?_⟩
    have hk := (h.compatible t.1 t.2).1
    have hi₀ : start+(m+i) ≤ t.1.k := by dsimp [j] at hk; omega
    have hi₁ : start+(m+(i+1)) ≤ t.1.k := by dsimp [j] at hk; omega
    have hh := hG t.1 t.2 (huj.trans_le hk) J
    have he' : Cs*(Real.sqrt ((d:ℝ)*U*((d:ℝ)*B))*((d:ℝ)*Q₁) /
        Real.sqrt t.1.cells.card + (d:ℝ)*E) ≤ e :=
      (mul_le_mul_of_nonneg_right (le_max_right Cg Cs) (by positivity)).trans (hRate t.1 t.2)
    have hh' : SpinLpLe _ p _ e := ⟨hh.1,hh.2.trans (ENNReal.ofReal_le_ofReal he')⟩
    convert hh' using 1
    funext q
    simp only [f,V,z,dite_eq_left hi₀,dite_eq_left hi₁,u]
    apply congrArg (fun v : ℝ => ((V t).card:ℝ)⁻¹*v)
    apply Finset.sum_congr rfl
    intro x hx
    rw [hread (fun y => (q ⟨start+(m+(i+1)),by omega⟩
      ((t.1.X.per (start+(m+(i+1)))).proj (z (m+(i+1)) x+y)) : Amb n))]
    have heq₀ : start+(m+i) = start+m+i := by omega
    have heq₁ : start+(m+(i+1)) = start+m+i+1 := by omega
    have h₀ : (fun y : Lattice => (q ⟨start+(m+i),by omega⟩
        ((t.1.X.per (start+(m+i))).proj (tupleShift φ L j (start+(m+i)) x+y)) : Amb n)) =
        (fun y => (q ⟨start+m+i,by omega⟩ ((t.1.X.per (start+m+i)).proj
          (tupleShift φ L j (start+m+i) x+y)) : Amb n)) := by
      funext y
      exact history_read_eq q hi₀ (by omega) heq₀ _ _ (by rw [heq₀])
    have h₁ : (fun y : Lattice => (q ⟨start+(m+(i+1)),by omega⟩
        ((t.1.X.per (start+(m+(i+1)))).proj (z (m+(i+1)) x+y)) : Amb n)) =
        (fun y => (q ⟨start+m+i+1,by omega⟩ ((t.1.X.per (start+m+i+1)).proj
          (tupleShift φ L j (start+m+i+1) x+y)) : Amb n)) := by
      funext y
      exact history_read_eq q hi₁ (by omega) heq₁ _ _ (by dsimp [z]; rw [heq₁])
    have hh₀ := congrArg (fun f : Lattice → Amb n => A.test (fun y => f y.1) J) h₀
    have hh₁ := congrArg (fun f : Lattice → Amb n => G.test (fun y => f y.1) J) h₁
    exact congrArg₂ (· - ·) hh₀ hh₁
  have hr₀ : r' 0 = 24^d*r m := by
    have hz := reducedMultiplier_zero (24^d)
    dsimp only [r',r]
    rw [hz,Nat.add_zero,radius_nat_mul]
  obtain ⟨G,hG⟩ := tuple_transport (P := P) (Ω := Ω) hd h.B_nonneg μ p
    (le_trans (by norm_num) hp) o r f V z m c
    (fun _ => e) (fun _ _ => he) F hgroup' o' r' hcentre hr₀ hsingle'
  have hrad : r' c = spinRadius 1 (b j) := by
    dsimp only [r',j]
    rw [reducedMultiplier_one (by have := pow_pos (by decide : 0 < (24:ℕ)) d; omega) hc]
    norm_num
  have hS : spinWindow (o' c) (r' c) = spinWindow 0 (spinRadius 1 (b j)) := by
    rw [hterminal,hrad]
  obtain ⟨G',hread⟩ := change_local_window hS rfl G
  refine ⟨G',fun t ht hj J => ?_⟩
  have hG' := hG (⟨t,ht⟩ : P) J
  have hsum : ((∑ i ∈ Finset.range m, e)+(∑ i ∈ Finset.range c, e)) =
      (m+c:ℝ)*e := by simp; ring
  rw [hsum] at hG'
  have hstart : start ≤ t.k := by dsimp [j] at hj; omega
  convert hG' using 1
  funext q
  simp only [f,V,z,Nat.add_zero,dite_eq_left hstart]
  have hj' : start+(m+c) = j := by dsimp [j]; omega
  have hj'' : start+(m+c) ≤ t.k := hj'.trans_le hj
  simp only [hj',dite_eq_left hj,tupleShift_terminal]
  apply congrArg (fun v : ℝ => (t.cells.card:ℝ)⁻¹*v)
  apply Finset.sum_congr rfl
  intro x hx
  rw [hread (fun y => (q ⟨j,by omega⟩ ((t.X.per j).proj (x+y)) : Amb n))]
  congr 1
  apply congrArg (fun f => G.test f J)
  funext y
  exact history_read_eq q hj hj'' hj'.symm _ _ rfl

end SigmaModel.MobRadialReduction





