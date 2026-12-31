module

public import SigmaModel.Proofs.Step.Taylor.EnergyMatch
public import SigmaModel.Proofs.Step.Taylor.EnergyRemainder

/-! Jets of an individual clipped energy pair and its sixth-order remainder (L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical Tools

/-- Averaging any finite family with a common jet bound retains the bound. -/
theorem jetAt_average {G J : Type} {n r : ℕ} {u N : ℝ} {V : Config G n}
    (S : Finset J) (f : J → Config G n → ℝ) (hN : 0 ≤ N)
    (h : ∀ i ∈ S, JetAt r u (f i) V N) :
    JetAt r u (fun v => (∑ i ∈ S, f i v) / S.card) V N := by
  by_cases hS : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hj := jetAt_smul (jetAt_sum S f (fun _ => N) h) (S.card : ℝ)⁻¹
    have he : (fun v => (∑ i ∈ S, f i v) / S.card) =
        fun v => (S.card : ℝ)⁻¹ • ∑ i ∈ S, f i v := by
      funext v
      rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [he]
    apply jetAt_mono hj
    rw [abs_of_pos (inv_pos.mpr hc), Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simpa using jetAt_mono (jetAt_const (G := G) (r := r) (u := u) (V := V) (0 : ℝ))
      (by simpa using hN)

private theorem single_turn_remainder :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ} (X : StepData) (Y : Lattice)
      (V : Config Lattice n) (u B : ℝ), 0 ≤ B → B ≤ 1 →
      (∀ x, JetAt 8 u (fun v => (clipped X Y v x : Amb n) - (v Y : Amb n)) V B) →
      ∀ (γ : Bool × Bool × Bool) (f h : EdgeOf Lattice),
        JetAt 8 u (fun v =>
          inner ℝ (Periods.plane.diff (Restoration.turned γ Y (clipped X Y v)) f)
            (Periods.plane.diff (Restoration.turned γ Y (clipped X Y v)) h) -
          inner ℝ (edgeDifference (tangentTurn X Y γ v) f)
            (edgeDifference (tangentTurn X Y γ v) h) -
          inner ℝ (edgeDifference (normalTurn X Y γ v) f)
            (edgeDifference (normalTurn X Y γ v) h)) V (C₀ * B ^ 6) := by
  obtain ⟨C₀, hC₀, hrem⟩ := chord_energy_remainder 8
  refine ⟨C₀, hC₀, ?_⟩
  intro n X Y V u B hB hB₁ hrel γ f h
  let A (x : Lattice) (v : Config Lattice n) := clipped X Y v (Y + symMap γ (x - Y))
  have hh := hrem (G := Lattice) (J := Lattice) (n := n) (u := u) (V := V) (B := B)
    (fun v => v Y) A hB hB₁ (fun x => hrel (Y + symMap γ (x - Y)))
    f.1 (f.1 + unitStep f.2) h.1 (h.1 + unitStep h.2)
  convert hh using 1
  funext v
  change inner ℝ ((A (f.1 + unitStep f.2) v : Amb n) - A f.1 v)
    ((A (h.1 + unitStep h.2) v : Amb n) - A h.1 v) - _ - _ = _
  simp only [A, edgeDifference, tangentTurn, normalTurn, Real.inner_apply]
  ring

private theorem atom_remainder_bound :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ} (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
      (V : Config Lattice n) (u B : ℝ), 0 ≤ B → B ≤ 1 →
      (∀ x, JetAt 8 u (fun v => (clipped X Y v x : Amb n) - (v Y : Amb n)) V B) →
      ∀ l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
        JetAt 8 u (fun v => R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v) -
          tangentAtom R X Y l v - normalAtom R X Y l v) V
          (C₀ * |energyPairCoeff R Y l.1 l.2.1 l.2.2| * B ^ 6) := by
  obtain ⟨C₀, hC₀, hrem⟩ := single_turn_remainder
  refine ⟨C₀, hC₀, ?_⟩
  intro n R X Y V u B hB hB₁ hrel l
  let a := energyPairCoeff R Y l.1 l.2.1 l.2.2
  let A (γ : Bool × Bool × Bool) (x : Lattice) (v : Config Lattice n) :=
    clipped X Y v (Y + symMap γ (x - Y))
  let F (γ : Bool × Bool × Bool) (f : EdgeOf Lattice) (v : Config Lattice n) :=
    (A γ (f.1 + unitStep f.2) v : Amb n) - A γ f.1 v
  have hA : (fun v => R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v)) =
      (fun v => a * ((∑ γ ∈ R.sym, inner ℝ (F γ l.2.1 v) (F γ l.2.2 v)) / R.sym.card)) := by
    funext v
    simp only [Restoration.squareAvg, squarePart_eq_pair]
    change (∑ γ ∈ R.sym, a * inner ℝ (F γ l.2.1 v) (F γ l.2.2 v)) / R.sym.card = _
    rw [← Finset.mul_sum]
    ring
  have hDiff : (fun v => R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v) -
      tangentAtom R X Y l v - normalAtom R X Y l v) = fun v =>
      a * ((∑ γ ∈ R.sym, inner ℝ (F γ l.2.1 v) (F γ l.2.2 v)) / R.sym.card) -
        tangentAtom R X Y l v - normalAtom R X Y l v := by
    funext v
    rw [congrFun hA v]
  rw [hDiff]
  unfold tangentAtom normalAtom
  have he : (fun v => a * (∑ γ ∈ R.sym,
      inner ℝ (F γ l.2.1 v) (F γ l.2.2 v)) / R.sym.card -
      a * (∑ γ ∈ R.sym, inner ℝ (edgeDifference (tangentTurn X Y γ v) l.2.1)
        (edgeDifference (tangentTurn X Y γ v) l.2.2)) / R.sym.card -
      a * (∑ γ ∈ R.sym, inner ℝ (edgeDifference (normalTurn X Y γ v) l.2.1)
        (edgeDifference (normalTurn X Y γ v) l.2.2)) / R.sym.card) =
      fun v => a * ((∑ γ ∈ R.sym,
        (inner ℝ (F γ l.2.1 v) (F γ l.2.2 v) -
          inner ℝ (edgeDifference (tangentTurn X Y γ v) l.2.1)
            (edgeDifference (tangentTurn X Y γ v) l.2.2) -
          inner ℝ (edgeDifference (normalTurn X Y γ v) l.2.1)
            (edgeDifference (normalTurn X Y γ v) l.2.2))) / R.sym.card) := by
    funext v
    simp only [Finset.sum_sub_distrib]
    ring
  simp only [← mul_div_assoc]
  change JetAt 8 u _ V _
  rw [he]
  have hj := jetAt_average R.sym
    (fun γ v => inner ℝ (F γ l.2.1 v) (F γ l.2.2 v) -
      inner ℝ (edgeDifference (tangentTurn X Y γ v) l.2.1)
        (edgeDifference (tangentTurn X Y γ v) l.2.2) -
      inner ℝ (edgeDifference (normalTurn X Y γ v) l.2.1)
        (edgeDifference (normalTurn X Y γ v) l.2.2))
    (by positivity : 0 ≤ C₀ * B ^ 6) (fun γ _ =>
      hrem X Y V u B hB hB₁ hrel γ l.2.1 l.2.2)
  apply jetAt_mono (jetAt_smul hj a)
  exact le_of_eq (by ring)

/-- The clipped energy atom has second-order size, its normal approximation has fourth-order
size, and its remaining term has sixth-order size. -/
theorem energy_atom_jets :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
      (V : Config Lattice n) (u B : ℝ), 0 ≤ B → B ≤ 1 →
      (∀ x, JetAt 8 u (fun v => (clipped X Y v x : Amb n) - (v Y : Amb n)) V B) →
      (∀ x, JetAt 8 u (fun v => tang (v Y : Amb n) (clipped X Y v x)) V B) →
      ∀ l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
        let a := |energyPairCoeff R Y l.1 l.2.1 l.2.2|
        JetAt 8 u (fun v => R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v))
            V (C * a * B ^ 2) ∧
        JetAt 8 u (normalAtom R X Y l) V (C * a * B ^ 4) ∧
        JetAt 8 u (fun v => R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v) -
          tangentAtom R X Y l v - normalAtom R X Y l v) V (C * a * B ^ 6) := by
  obtain ⟨C₀, hC₀, hrem⟩ := atom_remainder_bound
  let Q : ℝ := 2 ^ 8 * (((8 : ℝ) + 1) ^ 8) ^ 2
  let C := 1 + 4 * Q + Q ^ 3 + C₀
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith [pow_nonneg hQ 3]
  refine ⟨C, hC, ?_⟩
  intro n R X Y V u B hB hB₁ hrel htan l
  let a := energyPairCoeff R Y l.1 l.2.1 l.2.2
  let A (γ : Bool × Bool × Bool) (x : Lattice) (v : Config Lattice n) :=
    clipped X Y v (Y + symMap γ (x - Y))
  let F (γ : Bool × Bool × Bool) (f : EdgeOf Lattice) (v : Config Lattice n) :=
    (A γ (f.1 + unitStep f.2) v : Amb n) - A γ f.1 v
  have hF (γ : Bool × Bool × Bool) (f : EdgeOf Lattice) :
      JetAt 8 u (F γ f) V (2 * B) := by
    have h₁ := hrel (Y + symMap γ (f.1 + unitStep f.2 - Y))
    have h₂ := hrel (Y + symMap γ (f.1 - Y))
    convert jetAt_sub h₁ h₂ using 1
    · funext v
      dsimp [F, A]
      abel
    · ring
  have hP (γ : Bool × Bool × Bool) (x : Lattice) :
      JetAt 8 u (fun v => normalTurn X Y γ v x) V (Q * B ^ 2 / 2) := by
    have h := htan (Y + symMap γ (x - Y))
    convert jetAt_smul (jetAt_inner h h) (-1 / 2) using 1
    · funext v
      simp only [normalTurn, tangentTurn, smul_eq_mul, real_inner_self_eq_norm_sq]
      ring
    · norm_num [Q]
      ring
  have hD (γ : Bool × Bool × Bool) (f : EdgeOf Lattice) :
      JetAt 8 u (fun v => edgeDifference (normalTurn X Y γ v) f) V (Q * B ^ 2) := by
    unfold edgeDifference
    convert jetAt_sub (hP γ (f.1 + unitStep f.2)) (hP γ f.1) using 1
    ring
  have hA : (fun v => R.squareAvg Y l.1 l.2.1 l.2.2 (clipped X Y v)) =
      (fun v => a * ((∑ γ ∈ R.sym, inner ℝ (F γ l.2.1 v) (F γ l.2.2 v)) / R.sym.card)) := by
    funext v
    simp only [Restoration.squareAvg, squarePart_eq_pair]
    change (∑ γ ∈ R.sym, a * inner ℝ (F γ l.2.1 v) (F γ l.2.2 v)) / R.sym.card = _
    rw [← Finset.mul_sum]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]
    have hj := jetAt_average R.sym (fun γ v => inner ℝ (F γ l.2.1 v) (F γ l.2.2 v))
      (by positivity : 0 ≤ 4 * Q * B ^ 2) (fun γ _ => by
        convert jetAt_inner (hF γ l.2.1) (hF γ l.2.2) using 1
        dsimp [Q]
        ring)
    apply jetAt_mono (jetAt_smul hj a)
    dsimp [C]
    have he : 4 * Q ≤ 1 + 4 * Q + Q ^ 3 + C₀ := by
      linarith [pow_nonneg hQ 3]
    calc
      _ = (4 * Q) * |a| * B ^ 2 := by ring
      _ ≤ _ := by gcongr
  · unfold normalAtom
    have hj := jetAt_average R.sym
      (fun γ v => inner ℝ (edgeDifference (normalTurn X Y γ v) l.2.1)
        (edgeDifference (normalTurn X Y γ v) l.2.2)) (by positivity : 0 ≤ Q ^ 3 * B ^ 4)
      (fun γ _ => by
        convert jetAt_mul (hD γ l.2.1) (hD γ l.2.2) using 1
        · funext v
          rw [Real.inner_apply, mul_comm]
        · dsimp [Q]
          ring)
    apply jetAt_mono (jetAt_smul hj a)
    have he : Q ^ 3 ≤ C := by dsimp [C]; linarith
    calc
      _ = Q ^ 3 * |a| * B ^ 4 := by ring
      _ ≤ _ := by gcongr
  · apply jetAt_mono (hrem R X Y V u B hB hB₁ hrel l)
    have heC : C₀ ≤ C := by dsimp [C]; linarith [pow_nonneg hQ 3]
    gcongr

end SigmaModel.ModelTaylorAux



