module

public import KPZ.Proofs.Sec06.Futures.Kernel
import KPZ.Proofs.Sec06.Futures.ProfileKernel
import Mathlib.MeasureTheory.Constructions.Pi

/-! Block coordinates and the product laws for the initial positions
and the two futures in the proof of Lemma 6.7. -/

open MeasureTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

/-- Concatenate the outputs in the observation order. -/
@[expose] public def joinBlocks {n₀ n₁ n₂ : ℕ}
    (Z : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane))) :
    Fin (n₀+n₁+n₂) → Plane :=
  Fin.append (Fin.append Z.1 Z.2.1) Z.2.2

/-- The subtuple of (n) positions following (o) positions. -/
@[expose] public def block {m n o : ℕ} (h : o + n ≤ m) (Z : Fin m → Plane) :
    Fin n → Plane :=
  fun i => Z ⟨o + i, by omega⟩

public theorem measurable_block {m n o : ℕ} (h : o+n ≤ m) : Measurable (block h) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (⟨o+i, by omega⟩ : Fin m)

private theorem measurable_append {m n : ℕ} :
    Measurable (fun Z : (Fin m → Plane) × (Fin n → Plane) => Fin.append Z.1 Z.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using (show Measurable (fun Z : (Fin m → Plane) × (Fin n → Plane) => Z.1 i) from
      (measurable_pi_apply i).comp measurable_fst)
  | right i => simpa only [Fin.append_right] using (show Measurable (fun Z : (Fin m → Plane) × (Fin n → Plane) => Z.2 i) from
      (measurable_pi_apply i).comp measurable_snd)

public theorem measurable_joinBlocks (n₀ n₁ n₂ : ℕ) :
    Measurable (joinBlocks (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)) :=
  measurable_append.comp ((measurable_append.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    measurable_snd.snd)

public theorem block_joinBlocks_initial {n₀ n₁ n₂ : ℕ}
    (Z : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane))) :
    block (o := 0) (n := n₀) (by omega) (joinBlocks Z) = Z.1 := by
  funext i
  have hi : (⟨0 + i, by omega⟩ : Fin (n₀+n₁+n₂)) = (i.castAdd n₁).castAdd n₂ :=
    Fin.ext (Nat.zero_add _)
  change joinBlocks Z ⟨0 + i, by omega⟩ = _
  rw [hi]
  exact (Fin.append_left _ _ (Fin.castAdd n₁ i)).trans (Fin.append_left _ _ i)

public theorem block_joinBlocks_first {n₀ n₁ n₂ : ℕ}
    (Z : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane))) :
    block (o := n₀) (n := n₁) (by omega) (joinBlocks Z) = Z.2.1 := by
  funext i
  exact (Fin.append_left _ _ (Fin.natAdd n₀ i)).trans (Fin.append_right _ _ i)

public theorem block_joinBlocks_second {n₀ n₁ n₂ : ℕ}
    (Z : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane))) :
    block (o := n₀+n₁) (n := n₂) (by omega) (joinBlocks Z) = Z.2.2 := by
  funext i
  exact Fin.append_right _ _ i

public theorem block_add {m n o : ℕ} (h : o+n ≤ m) (X Y : Fin m → Plane) :
    block h (X+Y) = block h X + block h Y := rfl

private theorem append_add {m n : ℕ} (x u : Fin m → Plane) (y v : Fin n → Plane) :
    Fin.append (x+u) (y+v) = Fin.append x y + Fin.append u v := by
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, Pi.add_apply]

public theorem joinBlocks_add {n₀ n₁ n₂ : ℕ}
    (Z H : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane))) :
    joinBlocks (Z+H) = joinBlocks Z + joinBlocks H := by
  simp only [joinBlocks, Prod.fst_add, Prod.snd_add, append_add]

private theorem append_lattice {m n : ℕ} {l : ℝ≥0∞} {x : Fin m → Plane} {y : Fin n → Plane}
    (hx : ∀ i, x i ∈ lattice l) (hy : ∀ i, y i ∈ lattice l) :
    ∀ i, Fin.append x y i ∈ lattice l := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hx i
  | right i => simpa only [Fin.append_right] using hy i

public theorem joinBlocks_lattice {n₀ n₁ n₂ : ℕ} {l : ℝ≥0∞}
    {Z : (Fin n₀ → Plane) × ((Fin n₁ → Plane) × (Fin n₂ → Plane))}
    (h₀ : ∀ i, Z.1 i ∈ lattice l) (h₁ : ∀ i, Z.2.1 i ∈ lattice l)
    (h₂ : ∀ i, Z.2.2 i ∈ lattice l) : ∀ i, joinBlocks Z i ∈ lattice l :=
  append_lattice (append_lattice h₀ h₁) h₂

private theorem zero_mem_lattice (l : ℝ≥0∞) : (0 : Plane) ∈ lattice l := by
  refine ⟨0, ?_⟩
  ext j
  change l.toReal * ((0 : ℤ) : ℝ) = 0
  rw [Int.cast_zero, mul_zero]

public theorem periodic_joinBlocks_first {n₀ n₁ n₂ : ℕ} {l : ℝ≥0∞}
    {f : (Fin (n₀+n₁+n₂) → Plane) → ℝ} (hf : IsPeriodicTest l f)
    (X : Fin n₀ → Plane) (Y : Fin n₂ → Plane) :
    IsPeriodicTest l (fun Z : Fin n₁ → Plane => f (joinBlocks (X,Z,Y))) := by
  intro β hβ Z
  have he : joinBlocks (X,Z+β,Y) = joinBlocks (X,Z,Y) +
      joinBlocks ((0 : Fin n₀ → Plane), β, (0 : Fin n₂ → Plane)) := by
    rw [← joinBlocks_add]
    simp
  change f (joinBlocks (X,Z+β,Y)) = _
  rw [he]
  exact hf _ (joinBlocks_lattice (fun _ => zero_mem_lattice l) hβ
    (fun _ => zero_mem_lattice l)) _

public theorem periodic_joinBlocks_second {n₀ n₁ n₂ : ℕ} {l : ℝ≥0∞}
    {f : (Fin (n₀+n₁+n₂) → Plane) → ℝ} (hf : IsPeriodicTest l f)
    (X : Fin n₀ → Plane) (Y : Fin n₁ → Plane) :
    IsPeriodicTest l (fun Z : Fin n₂ → Plane => f (joinBlocks (X,Y,Z))) := by
  intro β hβ Z
  have he : joinBlocks (X,Y,Z+β) = joinBlocks (X,Y,Z) +
      joinBlocks ((0 : Fin n₀ → Plane), (0 : Fin n₁ → Plane), β) := by
    rw [← joinBlocks_add]
    simp
  change f (joinBlocks (X,Y,Z+β)) = _
  rw [he]
  exact hf _ (joinBlocks_lattice (fun _ => zero_mem_lattice l)
    (fun _ => zero_mem_lattice l) hβ) _

/-- The row of two profile kernels, with the initial positions kept. -/
@[expose] public noncomputable def futureProfileRow (η : Mollifier) (d : ℝ)
    (l : ℝ≥0∞) (D₁ D₂ : ℕ → ℝ) (T : ℝ) (n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ)
    (ha : q₁+q₂ ≤ a) (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ)
    (Z : Fin (n₀+n₁+n₂+2*a) → Plane) : ℝ :=
  let Z₀ := block (n := n₀) (o := 0) (by omega) Z
  let Z₁ := block (n := n₁+2*q₁) (o := n₀) (by omega) Z
  let Z₂ := block (n := n₂+2*q₂) (o := n₀+n₁+2*q₁) (by omega) Z
  profileTrialTest η d l 1 D₁ (fun Y₁ =>
    profileTrialTest η d l 1 D₂ (fun Y₂ => f (joinBlocks (Z₀,Y₁,Y₂))) q₂ T r₂ Z₂) q₁ T r₁ Z₁

public theorem represented_futureProfileRow (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ) (ha : q₁+q₂ ≤ a) :
    Represented (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha) := by
  let A := Fin (n₀+n₁+n₂+2*a) → Plane
  let X₀ : A → Fin n₀ → Plane := block (o := 0) (by omega)
  let X₁ : A → Fin (n₁+2*q₁) → Plane := block (o := n₀) (by omega)
  let X₂ : A → Fin (n₂+2*q₂) → Plane := block (o := n₀+n₁+2*q₁) (by omega)
  have h₀ := represented_eval (g := X₀) (measurable_block _)
  have h₁ := (profileTrial_represented η hd hd₁ hl hlt one_pos hT D₁ hD₁ n₁ q₁ r₁).comap
    (g := X₁) (measurable_block _)
  have h₂ := (profileTrial_represented η hd hd₁ hl hlt one_pos hT D₂ hD₂ n₂ q₂ r₂).comap
    (g := X₂) (measurable_block _)
  exact represented_map (represented_prod h₀ (represented_prod h₁ h₂))
    (measurable_joinBlocks n₀ n₁ n₂)

end KPZ.Futures

namespace KPZ.Futures

open KPZ.Trial

/-- A product of the three requested block tests on the output space. -/
@[expose] public def blockTest {n₀ n₁ n₂ : ℕ}
    (f₀ : (Fin n₀ → Plane) → ℝ) (f₁ : (Fin n₁ → Plane) → ℝ) (f₂ : (Fin n₂ → Plane) → ℝ)
    (X : Fin (n₀+n₁+n₂) → Plane) : ℝ :=
  f₀ (block (o := 0) (by omega) X) * f₁ (block (o := n₀) (by omega) X) *
    f₂ (block (o := n₀+n₁) (by omega) X)

public theorem blockTest_unit {l : ℝ≥0∞} {n₀ n₁ n₂ : ℕ}
    {f₀ : (Fin n₀ → Plane) → ℝ} {f₁ : (Fin n₁ → Plane) → ℝ} {f₂ : (Fin n₂ → Plane) → ℝ}
    (h₀ : f₀ ∈ unitTests l n₀) (h₁ : f₁ ∈ unitTests l n₁) (h₂ : f₂ ∈ unitTests l n₂) :
    blockTest f₀ f₁ f₂ ∈ unitTests l (n₀+n₁+n₂) := by
  refine ⟨((h₀.1.comp (measurable_block _)).mul (h₁.1.comp (measurable_block _))).mul
    (h₂.1.comp (measurable_block _)), fun β hβ X => ?_, fun X => ?_⟩
  · unfold blockTest
    rw [block_add, block_add, block_add]
    rw [h₀.2.1 (block (o := 0) (by omega) β) (fun i => hβ _) (block (o := 0) (by omega) X),
      h₁.2.1 (block (o := n₀) (by omega) β) (fun i => hβ _) (block (o := n₀) (by omega) X),
      h₂.2.1 (block (o := n₀+n₁) (by omega) β) (fun i => hβ _)
        (block (o := n₀+n₁) (by omega) X)]
  · unfold blockTest
    simp only [abs_mul]
    have h := mul_le_mul (h₀.2.2 (block (o := 0) (by omega) X))
      (h₁.2.2 (block (o := n₀) (by omega) X)) (abs_nonneg _) zero_le_one
    exact (mul_le_mul h (h₂.2.2 (block (o := n₀+n₁) (by omega) X))
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

public theorem futureProfileRow_blockTest (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ} (ha : q₁+q₂ ≤ a)
    {f₀ : (Fin n₀ → Plane) → ℝ} {f₁ : (Fin n₁ → Plane) → ℝ} {f₂ : (Fin n₂ → Plane) → ℝ}
    (h₁ : f₁ ∈ unitTests l n₁) (h₂ : f₂ ∈ unitTests l n₂) (Z : Fin (n₀+n₁+n₂+2*a) → Plane) :
    futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha (blockTest f₀ f₁ f₂) Z =
      f₀ (block (o := 0) (by omega) Z) *
      profileTrialTest η d l 1 D₁ f₁ q₁ T r₁ (block (o := n₀) (by omega) Z) *
      profileTrialTest η d l 1 D₂ f₂ q₂ T r₂ (block (o := n₀+n₁+2*q₁) (by omega) Z) := by
  have hP₁ := profileTrial_represented η hd hd₁ hl hlt one_pos hT D₁ hD₁ n₁ q₁ r₁
  have hP₂ := profileTrial_represented η hd hd₁ hl hlt one_pos hT D₂ hD₂ n₂ q₂ r₂
  unfold futureProfileRow blockTest
  simp only [block_joinBlocks_initial, block_joinBlocks_first, block_joinBlocks_second]
  simp_rw [represented_smul_test hP₂ _ h₂.1 h₂.2.2]
  let w := f₀ (block (o := 0) (by omega) Z) *
    profileTrialTest η d l 1 D₂ f₂ q₂ T r₂ (block (o := n₀+n₁+2*q₁) (by omega) Z)
  have he (Y : Fin n₁ → Plane) : f₀ (block (o := 0) (by omega) Z) * f₁ Y *
      profileTrialTest η d l 1 D₂ f₂ q₂ T r₂ (block (o := n₀+n₁+2*q₁) (by omega) Z) =
      w * f₁ Y := by dsimp [w]; ring
  simp_rw [he, represented_smul_test hP₁ _ h₁.1 h₁.2.2]
  dsimp [w]
  ring

/-- The row of the two future kernels preserves periodicity and its norm is
bounded by the product of the two one-block bounds. -/
public theorem futureProfileRow_bound (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (D₁ D₂ : ℕ → ℝ)
    (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) {n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ} (ha : q₁+q₂ ≤ a)
    {C₁ C₂ : ℝ} (hC₂ : 0 < C₂)
    (h₁ : ∀ f ∈ unitTests l n₁, IsPeriodicTest l (profileTrialTest η d l 1 D₁ f q₁ T r₁) ∧
      ∀ Y, |profileTrialTest η d l 1 D₁ f q₁ T r₁ Y| ≤ C₁)
    (h₂ : ∀ f ∈ unitTests l n₂, IsPeriodicTest l (profileTrialTest η d l 1 D₂ f q₂ T r₂) ∧
      ∀ Y, |profileTrialTest η d l 1 D₂ f q₂ T r₂ Y| ≤ C₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    let R := futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f
    Measurable R ∧ IsPeriodicTest l R ∧ ∀ Z, |R Z| ≤ C₁*C₂ := by
  let A := Fin (n₀+n₁+n₂+2*a) → Plane
  let X₀ : A → Fin n₀ → Plane := block (o := 0) (by omega)
  let X₁ : A → Fin (n₁+2*q₁) → Plane := block (o := n₀) (by omega)
  let X₂ : A → Fin (n₂+2*q₂) → Plane := block (o := n₀+n₁+2*q₁) (by omega)
  let P₁ (g : (Fin n₁ → Plane) → ℝ) := profileTrialTest η d l 1 D₁ g q₁ T r₁
  let P₂ (g : (Fin n₂ → Plane) → ℝ) := profileTrialTest η d l 1 D₂ g q₂ T r₂
  let R (Z : A) (Y : Fin n₁ → Plane) := P₂ (fun W => f (joinBlocks (X₀ Z,Y,W))) (X₂ Z)
  have hP₁ : Represented P₁ := profileTrial_represented η hd hd₁ hl hlt one_pos hT D₁ hD₁ n₁ q₁ r₁
  have hP₂ : Represented P₂ := profileTrial_represented η hd hd₁ hl hlt one_pos hT D₂ hD₂ n₂ q₂ r₂
  have htest (Z : A) (Y : Fin n₁ → Plane) :
      (fun W => f (joinBlocks (X₀ Z,Y,W))) ∈ unitTests l n₂ :=
    ⟨hf.1.comp ((measurable_joinBlocks _ _ _).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))),
      periodic_joinBlocks_second hf.2.1 _ _, fun _ => hf.2.2 _⟩
  have hRb (Z : A) (Y : Fin n₁ → Plane) : |R Z Y| ≤ C₂ := (h₂ _ (htest Z Y)).2 _
  have hRp (Z : A) : IsPeriodicTest l (R Z) := by
    intro β hβ Y
    have he := funext (fun W => periodic_joinBlocks_first hf.2.1 (X₀ Z) W β hβ Y)
    exact congrArg (fun g => P₂ g (X₂ Z)) he
  have hRm (Z : A) : Measurable (R Z) :=
    represented_slice_measurable hP₂
      (hf.1.comp ((measurable_joinBlocks _ _ _).comp (measurable_const.prodMk measurable_id)))
      (fun z => hf.2.2 (joinBlocks (X₀ Z,z))) (X₂ Z)
  let g (Z : A) (Y : Fin n₁ → Plane) := C₂⁻¹ * R Z Y
  have hg (Z : A) : g Z ∈ unitTests l n₁ :=
    ⟨measurable_const.mul (hRm Z), fun β hβ Y => congrArg (C₂⁻¹ * ·) (hRp Z β hβ Y),
      fun Y => by
        dsimp only [g]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hC₂.le), ← div_eq_inv_mul]
        exact (div_le_one₀ hC₂).mpr (hRb Z Y)⟩
  change Measurable (fun Z => P₁ (R Z) (X₁ Z)) ∧ IsPeriodicTest l (fun Z => P₁ (R Z) (X₁ Z)) ∧ _
  refine ⟨represented_measurable (represented_futureProfileRow η hd hd₁ hl hlt D₁ D₂ hD₁ hD₂ hT
    n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha) hf.1 ⟨1,hf.2.2⟩, ?_, ?_⟩
  · intro β hβ Z
    have hR : R (Z+β) = R Z := by
      funext Y
      have he : (fun W : Fin n₂ → Plane => f (joinBlocks (X₀ (Z+β),Y,W))) =
          (fun W => f (joinBlocks (X₀ Z,Y,W))) := by
        funext W
        have hjoin : joinBlocks (X₀ (Z+β),Y,W) = joinBlocks (X₀ Z,Y,W) +
            joinBlocks (X₀ β,(0 : Fin n₁ → Plane),(0 : Fin n₂ → Plane)) := by
          rw [← joinBlocks_add]
          simp [X₀, block_add]
        rw [hjoin]
        exact hf.2.1 _ (joinBlocks_lattice (fun i => hβ _) (fun _ => zero_mem_lattice l)
          (fun _ => zero_mem_lattice l)) _
      dsimp only [R]
      rw [he]
      exact (h₂ _ (htest Z Y)).1 (X₂ β) (fun i => hβ _) (X₂ Z)
    have hperiod : IsPeriodicTest l (P₁ (R Z)) := by
      intro δ hδ Y
      have he : R Z = fun Y => C₂ * g Z Y := by
        funext W
        dsimp only [g]
        rw [← mul_assoc, mul_inv_cancel₀ hC₂.ne', one_mul]
      rw [he, represented_smul_test hP₁ _ (hg Z).1 (hg Z).2.2,
        represented_smul_test hP₁ _ (hg Z).1 (hg Z).2.2]
      exact congrArg (C₂ * ·) ((h₁ _ (hg Z)).1 δ hδ Y)
    change P₁ (R (Z+β)) (X₁ (Z+β)) = P₁ (R Z) (X₁ Z)
    rw [hR]
    exact hperiod (X₁ β) (fun i => hβ _) (X₁ Z)
  · intro Z
    change |P₁ (R Z) (X₁ Z)| ≤ _
    have he : R Z = fun Y => C₂ * g Z Y := by
      funext W
      dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ hC₂.ne', one_mul]
    rw [he, represented_smul_test hP₁ _ (hg Z).1 (hg Z).2.2,
      abs_mul, abs_of_pos hC₂, mul_comm C₁ C₂]
    exact mul_le_mul_of_nonneg_left ((h₁ _ (hg Z)).2 _) hC₂.le

end KPZ.Futures
