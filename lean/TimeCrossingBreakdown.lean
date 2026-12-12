import ReflectionPositivityAlgebra

/-!
# Module 2: Exact Breakdown of Strict Reflection Positivity under Time-Crossing Heat-Kernel Flow

Standalone zero-Mathlib Lean 4.36.0 formalization over an arbitrary linearly ordered field `K`:
1. 1D discrete Euclidean-time heat-kernel operators `G_tau` (Neumann/reflecting and periodic torus):
   exact commutation with `Theta`, doubly stochastic row/column sums, mass conservation, and
   `l2` contraction (`||G_tau^m f||_2^2 <= ||f||_2^2`) via Schur's test.
2. Exact single-spillover quadratic identity for the massive lattice propagator `K_rho(x,y) = rho^{|x-y|}`:
   for ANY `M >= 1` and ANY `g` supported on `{M-1, ..., 2M-1}`,
     `⟨Theta g, K_rho g⟩ = rho * A^2 + 2 * A * B + rho * B^2`
   with `B = g(M-1)` and `A = sum_{u=0}^{M-1} rho^u g(M+u)`.
3. Universal Parametric Breakdown Theorem: for EVERY `M >= 2`, EVERY `0 < rho < 1`, and EVERY
   `0 < tau <= 1/2`, an explicit two-site observable `f ∈ H_+` supported on `{M, M+1}` gives
     `⟨Theta(G_tau f), K_rho(G_tau f)⟩ = -2 * (1 - rho) * tau^2 < 0`.
4. Exact rational & integer witnesses (`M = 2`, `rho = 1/2`, `tau = 1/4`), universal ultralocal
   kernel breakdown (`-4 * tau^2 < 0`), periodic-torus wrap-around single-step breakdown at
   `t = 2M - 1`, and 2-step distance-`R=2` breakdown witness (`m = 1` preserves RP, `m = 2` breaks RP).
-/

namespace AlmostRPFlow

set_option linter.unusedSectionVars false

section HeatKernelOperators

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Matrix representation of the 1D Neumann (reflecting-boundary) discrete heat-kernel step `G_tau`
    on `Fin (2 * M)` (`M >= 1`). For `0 <= tau <= 1/2`, it is symmetric and doubly stochastic. -/
def heatMatNeumann (M : Nat) (tau : K) (i j : Fin (2 * M)) : K :=
  if i = j then
    if i.val = 0 ∨ i.val = 2 * M - 1 then 1 - tau else 1 - 2 * tau
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    tau
  else
    0

/-- Action of one Neumann discrete heat-kernel step on `f : Fin (2 * M) -> K`. -/
def heatStepNeumann {M : Nat} (tau : K) (f : Fin (2 * M) → K) : Fin (2 * M) → K :=
  matVec (heatMatNeumann M tau) f

/-- Iterated `m`-step Neumann discrete heat-kernel flow `G_tau^m`. -/
def heatIterNeumann {M : Nat} (tau : K) : Nat → (Fin (2 * M) → K) → (Fin (2 * M) → K)
  | 0, f => f
  | m + 1, f => heatStepNeumann tau (heatIterNeumann tau m f)

/-- Matrix representation of the 1D periodic-torus (`Z_{2M}`) discrete heat-kernel step (`M >= 2`). -/
def heatMatPeriodic (M : Nat) (tau : K) (i j : Fin (2 * M)) : K :=
  if i = j then
    1 - 2 * tau
  else if (i.val + 1) % (2 * M) = j.val ∨ (j.val + 1) % (2 * M) = i.val then
    tau
  else
    0

/-- Action of one periodic discrete heat-kernel step on `f : Fin (2 * M) -> K`. -/
def heatStepPeriodic {M : Nat} (tau : K) (f : Fin (2 * M) → K) : Fin (2 * M) → K :=
  matVec (heatMatPeriodic M tau) f

/-- Theorem 2.1: Symmetry and exact `Theta`-invariance of the Neumann heat-kernel matrix. -/
theorem heatMatNeumann_symm (M : Nat) (tau : K) : IsSymmetricKernel (heatMatNeumann M tau) := by
  intro i j
  unfold heatMatNeumann
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    have hadj : (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ (j.val + 1 = i.val ∨ i.val + 1 = j.val) :=
      Or.comm
    by_cases ha : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have ha' : j.val + 1 = i.val ∨ i.val + 1 = j.val := hadj.mp ha
      simp [hij, hji, ha, ha']
    · have ha' : ¬(j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun h => ha (hadj.mpr h)
      simp [hij, hji, ha, ha']

theorem heatMatNeumann_theta_inv (M : Nat) (tau : K) : IsThetaInvariant (heatMatNeumann M tau) := by
  intro i j
  unfold heatMatNeumann
  have heq : (linkReflect M i = linkReflect M j) ↔ (i = j) := by
    constructor
    · intro h; have := congrArg (linkReflect M) h; simpa [linkReflect_invol] using this
    · intro h; rw [h]
  have hbdry : ((linkReflect M i).val = 0 ∨ (linkReflect M i).val = 2 * M - 1) ↔
               (i.val = 0 ∨ i.val = 2 * M - 1) := by
    simp only [linkReflect]; omega
  have hadj : ((linkReflect M i).val + 1 = (linkReflect M j).val ∨
               (linkReflect M j).val + 1 = (linkReflect M i).val) ↔
              (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
    simp only [linkReflect]; omega
  by_cases hij : i = j
  · subst hij
    by_cases hb : i.val = 0 ∨ i.val = 2 * M - 1
    · have hb' := hbdry.mpr hb
      simp [hb, hb']
    · have hb' : ¬((linkReflect M i).val = 0 ∨ (linkReflect M i).val = 2 * M - 1) :=
        fun h => hb (hbdry.mp h)
      simp [hb, hb']
  · have hij' : linkReflect M i ≠ linkReflect M j := fun h => hij (heq.mp h)
    by_cases ha : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have ha' := hadj.mpr ha
      simp [hij, hij', ha, ha']
    · have ha' : ¬((linkReflect M i).val + 1 = (linkReflect M j).val ∨
                   (linkReflect M j).val + 1 = (linkReflect M i).val) :=
        fun h => ha (hadj.mp h)
      simp [hij, hij', ha, ha']

/-- Theorem 2.2: Exact Commutation of Time-Crossing Neumann Heat Flow with Time Reflection `Theta`. -/
theorem heatStepNeumann_commutes_theta {M : Nat} (tau : K) (f : Fin (2 * M) → K) :
    heatStepNeumann tau (thetaAct f) = thetaAct (heatStepNeumann tau f) := by
  funext i
  unfold heatStepNeumann matVec thetaAct
  rw [← sumN_thetaAct (fun j => heatMatNeumann M tau i j * f (linkReflect M j))]
  apply sumN_congr; intro j
  dsimp only [thetaAct]
  rw [linkReflect_invol, ← heatMatNeumann_theta_inv M tau i (linkReflect M j), linkReflect_invol]

/-- Exact entrywise non-negativity of `heatMatNeumann` for `0 <= tau <= 1/2`. -/
theorem heatMatNeumann_nonneg {M : Nat} {tau : K} (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1)
    (i j : Fin (2 * M)) : 0 ≤ heatMatNeumann M tau i j := by
  unfold heatMatNeumann
  split
  · split <;> grind
  · split
    · exact ht0
    · exact le_refl_K 0

/-- Exact explicit formula for `heatStepNeumann` on any `f : Fin (2 * M) -> K` (`M >= 1`). -/
theorem heatStepNeumann_eval {M : Nat} (hM : 1 ≤ M) (tau : K) (f : Fin (2 * M) → K)
    (i : Fin (2 * M)) :
    heatStepNeumann tau f i =
      if h0 : i.val = 0 then
        (1 - tau) * f ⟨0, by omega⟩ + tau * f ⟨1, by omega⟩
      else if hlast : i.val = 2 * M - 1 then
        tau * f ⟨2 * M - 2, by omega⟩ + (1 - tau) * f ⟨2 * M - 1, by omega⟩
      else
        tau * f ⟨i.val - 1, by omega⟩ + (1 - 2 * tau) * f i + tau * f ⟨i.val + 1, by omega⟩ := by
  unfold heatStepNeumann matVec
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    let j1 : Fin (2 * M) := ⟨1, by omega⟩
    have hsplit : sumN (2 * M) (fun j => heatMatNeumann M tau i j * f j) =
        sumN (2 * M) (fun j =>
          (if j = i then (1 - tau) * f i else 0) +
          (if j = j1 then tau * f j1 else 0)) := by
      apply sumN_congr; intro j
      unfold heatMatNeumann
      by_cases hij : i = j
      · subst hij
        have hj1 : i ≠ j1 := by intro hc; have := congrArg Fin.val hc; simp [j1] at this; omega
        simp only [↓reduceIte, h0, true_or, hj1]; grind
      · have hji : j ≠ i := fun h => hij h.symm
        by_cases hjj1 : j = j1
        · subst hjj1
          have hadj : i.val + 1 = j1.val ∨ j1.val + 1 = i.val := Or.inl (by simp [j1, h0])
          simp only [hij, hji, ↓reduceIte, hadj]; grind
        · have hnadj : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
            intro hc
            rcases hc with hc1 | hc2
            · apply hjj1; apply Fin.ext; simp [j1]; omega
            · omega
          simp only [hij, hji, hjj1, hnadj, ↓reduceIte]; grind
    rw [hsplit, sumN_add, sumN_delta, sumN_delta]
    have hf0 : f i = f ⟨0, by omega⟩ := congrArg f hi0
    rw [hf0]
  · simp only [h0, ↓reduceDIte]
    by_cases hlast : i.val = 2 * M - 1
    · simp only [hlast, ↓reduceDIte]
      have hil : i = ⟨2 * M - 1, by omega⟩ := Fin.ext hlast
      let jm : Fin (2 * M) := ⟨2 * M - 2, by omega⟩
      have hsplit : sumN (2 * M) (fun j => heatMatNeumann M tau i j * f j) =
          sumN (2 * M) (fun j =>
            (if j = jm then tau * f jm else 0) +
            (if j = i then (1 - tau) * f i else 0)) := by
        apply sumN_congr; intro j
        unfold heatMatNeumann
        by_cases hij : i = j
        · subst hij
          have hjm : i ≠ jm := by intro hc; have := congrArg Fin.val hc; simp [jm] at this; omega
          simp only [↓reduceIte, hlast, or_true, hjm]; grind
        · have hji : j ≠ i := fun h => hij h.symm
          by_cases hjjm : j = jm
          · subst hjjm
            have hadj : i.val + 1 = jm.val ∨ jm.val + 1 = i.val := Or.inr (by simp [jm]; omega)
            simp only [hij, hji, ↓reduceIte, hadj]; grind
          · have hnadj : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
              intro hc
              rcases hc with hc1 | hc2
              · omega
              · apply hjjm; apply Fin.ext; simp [jm]; omega
            simp only [hij, hji, hjjm, hnadj, ↓reduceIte]; grind
      rw [hsplit, sumN_add, sumN_delta, sumN_delta]
      have hfl : f i = f ⟨2 * M - 1, by omega⟩ := congrArg f hil
      rw [hfl]
    · simp only [hlast, ↓reduceDIte]
      let jl : Fin (2 * M) := ⟨i.val - 1, by omega⟩
      let jr : Fin (2 * M) := ⟨i.val + 1, by omega⟩
      have hsplit : sumN (2 * M) (fun j => heatMatNeumann M tau i j * f j) =
          sumN (2 * M) (fun j =>
            (if j = jl then tau * f jl else 0) +
            ((if j = i then (1 - 2 * tau) * f i else 0) +
             (if j = jr then tau * f jr else 0))) := by
        apply sumN_congr; intro j
        unfold heatMatNeumann
        by_cases hij : i = j
        · subst hij
          have hjl : i ≠ jl := by intro hc; have := congrArg Fin.val hc; simp [jl] at this; omega
          have hjr : i ≠ jr := by intro hc; have := congrArg Fin.val hc; simp [jr] at this
          have hnb : ¬(i.val = 0 ∨ i.val = 2 * M - 1) := by omega
          simp only [↓reduceIte, hjl, hjr, hnb]; grind
        · have hji : j ≠ i := fun h => hij h.symm
          by_cases hjjl : j = jl
          · subst hjjl
            have hjr : jl ≠ jr := by intro hc; have := congrArg Fin.val hc; simp [jl, jr] at this
            have hadj : i.val + 1 = jl.val ∨ jl.val + 1 = i.val := Or.inr (by simp [jl]; omega)
            simp only [hij, hji, ↓reduceIte, hjr, hadj]; grind
          · by_cases hjjr : j = jr
            · subst hjjr
              have hadj : i.val + 1 = jr.val ∨ jr.val + 1 = i.val := Or.inl (by simp [jr])
              simp only [hij, hji, hjjl, ↓reduceIte, hadj]; grind
            · have hnadj : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
                intro hc
                rcases hc with hc1 | hc2
                · apply hjjr; apply Fin.ext; simp [jr]; omega
                · apply hjjl; apply Fin.ext; simp [jl]; omega
              simp only [hij, hji, hjjl, hjjr, hnadj, ↓reduceIte]; grind
      rw [hsplit, sumN_add, sumN_add, sumN_delta, sumN_delta, sumN_delta]
      grind

/-- Theorem 2.3: Exact Doubly Stochastic Row & Column Sums (`= 1`) of `heatMatNeumann` (`M >= 1`). -/
theorem heatMatNeumann_row_sum {M : Nat} (hM : 1 ≤ M) {tau : K}
    (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1) (i : Fin (2 * M)) :
    sumN (2 * M) (fun j => absK (heatMatNeumann M tau i j)) = 1 := by
  have h1 : sumN (2 * M) (fun j => absK (heatMatNeumann M tau i j)) =
            heatStepNeumann tau (fun _ => (1 : K)) i := by
    unfold heatStepNeumann matVec
    apply sumN_congr; intro j
    rw [absK_of_nonneg (heatMatNeumann_nonneg ht0 ht1 i j)]; grind
  rw [h1, heatStepNeumann_eval hM]
  split
  · grind
  · split <;> grind

theorem heatMatNeumann_col_sum {M : Nat} (hM : 1 ≤ M) {tau : K}
    (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1) (j : Fin (2 * M)) :
    sumN (2 * M) (fun i => absK (heatMatNeumann M tau i j)) = 1 := by
  have h1 : sumN (2 * M) (fun i => absK (heatMatNeumann M tau i j)) =
            sumN (2 * M) (fun i => absK (heatMatNeumann M tau j i)) := by
    apply sumN_congr; intro i; rw [heatMatNeumann_symm M tau i j]
  rw [h1]
  exact heatMatNeumann_row_sum hM ht0 ht1 j

/-- Theorem 2.4: Exact `l2` Contraction of Single-Step and `m`-Step Neumann Heat Flow (`||G_tau^m f||_2^2 <= ||f||_2^2`). -/
theorem heatStepNeumann_l2_contraction {M : Nat} (hM : 1 ≤ M) {tau : K}
    (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1) (f : Fin (2 * M) → K) :
    sqNormN (heatStepNeumann tau f) ≤ sqNormN f := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h := schur_test_l2 (heatMatNeumann M tau) f (by grind : (0 : K) ≤ 1) (by grind : (0 : K) ≤ 1)
    (fun i => by rw [heatMatNeumann_row_sum hM ht0 ht1 i]; exact le_refl_K 1)
    (fun j => by rw [heatMatNeumann_col_sum hM ht0 ht1 j]; exact le_refl_K 1)
  unfold heatStepNeumann
  grind

theorem heatIterNeumann_l2_contraction {M : Nat} (hM : 1 ≤ M) {tau : K}
    (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1) (m : Nat) (f : Fin (2 * M) → K) :
    sqNormN (heatIterNeumann tau m f) ≤ sqNormN f := by
  induction m with
  | zero => exact le_refl_K _
  | succ k ih =>
    have hstep := heatStepNeumann_l2_contraction hM ht0 ht1 (heatIterNeumann tau k f)
    unfold heatIterNeumann
    grind

/-- Theorem 2.5: Exact Mass Conservation `sum_i (G_tau f)(i) = sum_i f(i)` for Neumann Heat Flow. -/
theorem heatStepNeumann_preserves_sum {M : Nat} (hM : 1 ≤ M) {tau : K}
    (ht0 : 0 ≤ tau) (ht1 : 2 * tau ≤ 1) (f : Fin (2 * M) → K) :
    sumN (2 * M) (heatStepNeumann tau f) = sumN (2 * M) f := by
  unfold heatStepNeumann matVec
  rw [sumN_swap]
  apply sumN_congr; intro j
  rw [sumN_mul_right]
  have hcol : sumN (2 * M) (fun i => heatMatNeumann M tau i j) = 1 := by
    have heq : sumN (2 * M) (fun i => heatMatNeumann M tau i j) =
               sumN (2 * M) (fun i => absK (heatMatNeumann M tau i j)) := by
      apply sumN_congr; intro i
      exact (absK_of_nonneg (heatMatNeumann_nonneg ht0 ht1 i j)).symm
    rw [heq]
    exact heatMatNeumann_col_sum hM ht0 ht1 j
  rw [hcol]; grind

end HeatKernelOperators

/-! ## Section 2: Exact Single-Spillover Algebraic Identity & Universal Time-Crossing RP Breakdown -/

section TimeCrossingBreakdownTheorems

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Spillover support predicate: `g` vanishes on `{0, ..., M - 2}` (spills at most 1 site across the plane). -/
def SingleSpillover {M : Nat} (g : Fin (2 * M) → K) : Prop :=
  ∀ x : Fin (2 * M), x.val + 1 < M → g x = 0

/-- A single Neumann heat-kernel step applied to any `f ∈ H_+` satisfies `SingleSpillover`. -/
theorem heatStepNeumann_single_spillover {M : Nat} (hM : 1 ≤ M) (tau : K)
    {f : Fin (2 * M) → K} (hf : InHalfSpacePlus f) :
    SingleSpillover (heatStepNeumann tau f) := by
  intro x hx
  rw [heatStepNeumann_eval hM]
  split
  · rename_i h0
    have hlt0 : (⟨0, by omega⟩ : Fin (2 * M)).val < M := by dsimp; omega
    have hlt1 : (⟨1, by omega⟩ : Fin (2 * M)).val < M := by dsimp; omega
    rw [hf ⟨0, by omega⟩ hlt0, hf ⟨1, by omega⟩ hlt1]; grind
  · split
    · omega
    · have hltm : (⟨x.val - 1, by omega⟩ : Fin (2 * M)).val < M := by dsimp; omega
      have hltx : x.val < M := by omega
      have hltp : (⟨x.val + 1, by omega⟩ : Fin (2 * M)).val < M := by dsimp; omega
      rw [hf ⟨x.val - 1, by omega⟩ hltm, hf x hltx, hf ⟨x.val + 1, by omega⟩ hltp]
      grind

/-- Theorem 2.6: Exact Closed-Form Single-Spillover Identity for the Massive Propagator `K_rho`.
    For ANY `M >= 1`, ANY `rho`, and ANY `g` supported on `{M-1, M, ..., 2*M-1}`:
      `⟨Theta g, K_rho g⟩ = rho * A^2 + 2 * A * B + rho * B^2`
    where `B = g(M - 1)` and `A = sum_{u=0}^{M-1} rho^u * g(M + u)`. -/
theorem expKernel_single_spillover_identity {M : Nat} (hM : 1 ≤ M) (rho : K)
    {g : Fin (2 * M) → K} (hg : SingleSpillover g) :
    osForm (expKernel M rho) g g =
      let B := g ⟨M - 1, by omega⟩
      let A := sumN M (fun u => powK rho u.val * g (posIdx M u))
      rho * (A * A) + 2 * (A * B) + rho * (B * B) := by
  dsimp only
  rw [osForm_halfspace_splitting (expKernel_symm M rho) (expKernel_theta_inv M rho) g]
  -- Term 1: osForm on projPlus g = rho * A^2
  have hplus : osForm (expKernel M rho) (projPlus g) (projPlus g) =
      rho * (sumN M (fun u => powK rho u.val * g (posIdx M u))) *
            (sumN M (fun u => powK rho u.val * g (posIdx M u))) := by
    rw [expKernel_osForm_eq M rho (projPlus_in_halfspace g)]
    have hc : sumN M (fun u => powK rho u.val * projPlus g (posIdx M u)) =
              sumN M (fun u => powK rho u.val * g (posIdx M u)) := by
      apply sumN_congr; intro u
      have hm : M ≤ (posIdx M u).val := by simp only [posIdx]; omega
      simp only [projPlus, hm, ↓reduceIte]
    rw [hc]
  -- Helper: projMinus g is a single Kronecker delta at M - 1 with value B = g(M - 1)
  have hpm : ∀ x : Fin (2 * M),
      projMinus g x = if x = ⟨M - 1, by omega⟩ then g ⟨M - 1, by omega⟩ else 0 := by
    intro x
    unfold projMinus
    by_cases hx : x = ⟨M - 1, by omega⟩
    · subst hx
      have hlt : M - 1 < M := by omega
      simp [hlt]
    · by_cases hlt : x.val < M
      · have hlt2 : x.val + 1 < M := by
          have hne : x.val ≠ M - 1 := fun h => hx (Fin.ext h)
          omega
        simp [hlt, hx, hg x hlt2]
      · simp [hlt, hx]
  -- Term 2: osForm on projMinus g = rho * B^2
  have hminus : osForm (expKernel M rho) (projMinus g) (projMinus g) =
      rho * (g ⟨M - 1, by omega⟩ * g ⟨M - 1, by omega⟩) := by
    unfold osForm
    have hrew : sumN (2 * M) (fun i => sumN (2 * M) (fun j =>
        thetaAct (projMinus g) i * expKernel M rho i j * projMinus g j)) =
        sumN (2 * M) (fun i =>
          if i = ⟨M, by omega⟩ then
            sumN (2 * M) (fun j =>
              if j = ⟨M - 1, by omega⟩ then
                g ⟨M - 1, by omega⟩ * expKernel M rho ⟨M, by omega⟩ ⟨M - 1, by omega⟩ * g ⟨M - 1, by omega⟩
              else 0)
          else 0) := by
      apply sumN_congr; intro i
      have hth : thetaAct (projMinus g) i =
          if i = ⟨M, by omega⟩ then g ⟨M - 1, by omega⟩ else 0 := by
        unfold thetaAct
        rw [hpm (linkReflect M i)]
        have hiff : linkReflect M i = ⟨M - 1, by omega⟩ ↔ i = ⟨M, by omega⟩ := by
          simp only [Fin.ext_iff, linkReflect]; omega
        by_cases hi : i = ⟨M, by omega⟩
        · subst hi
          have hi' : linkReflect M ⟨M, by omega⟩ = ⟨M - 1, by omega⟩ := hiff.mpr rfl
          simp only [↓reduceIte]
          split
          · rfl
          · exfalso; exact ‹¬linkReflect M ⟨M, _⟩ = ⟨M - 1, _⟩› hi'
        · have hi' : linkReflect M i ≠ ⟨M - 1, by omega⟩ := fun h => hi (hiff.mp h)
          simp only [hi, ↓reduceIte]
          split
          · exfalso; exact hi' ‹_›
          · rfl
      by_cases hi : i = ⟨M, by omega⟩
      · subst hi
        simp only [↓reduceIte]
        apply sumN_congr; intro j
        rw [hth, hpm j]
        simp only [↓reduceIte]
        by_cases hj : j = ⟨M - 1, by omega⟩
        · subst hj; simp
        · simp [hj]; grind
      · simp only [hi, ↓reduceIte]
        rw [sumN_congr (g := fun _ => (0 : K))]
        · exact sumN_const_zero (2 * M)
        · intro j; rw [hth]; simp [hi]; grind
    rw [hrew, sumN_delta, sumN_delta]
    have hd : expKernel M rho ⟨M, by omega⟩ ⟨M - 1, by omega⟩ = rho := by
      unfold expKernel natDist
      have hle : ¬(M ≤ M - 1) := by omega
      simp only [hle, ↓reduceIte]
      have h1 : M - (M - 1) = 1 := by omega
      rw [h1]; simp [powK]; grind
    rw [hd]; grind
  -- Term 3: cross term osForm (projMinus g) (projPlus g) = A * B
  have hcross : osForm (expKernel M rho) (projMinus g) (projPlus g) =
      sumN M (fun u => powK rho u.val * g (posIdx M u)) * g ⟨M - 1, by omega⟩ := by
    unfold osForm
    have hrew : sumN (2 * M) (fun i => sumN (2 * M) (fun j =>
        thetaAct (projMinus g) i * expKernel M rho i j * projPlus g j)) =
        sumN (2 * M) (fun i =>
          if i = ⟨M, by omega⟩ then
            g ⟨M - 1, by omega⟩ * sumN (2 * M) (fun j =>
              expKernel M rho ⟨M, by omega⟩ j * projPlus g j)
          else 0) := by
      apply sumN_congr; intro i
      have hth : thetaAct (projMinus g) i =
          if i = ⟨M, by omega⟩ then g ⟨M - 1, by omega⟩ else 0 := by
        unfold thetaAct
        rw [hpm (linkReflect M i)]
        have hiff : linkReflect M i = ⟨M - 1, by omega⟩ ↔ i = ⟨M, by omega⟩ := by
          simp only [Fin.ext_iff, linkReflect]; omega
        by_cases hi : i = ⟨M, by omega⟩
        · subst hi
          have hi' : linkReflect M ⟨M, by omega⟩ = ⟨M - 1, by omega⟩ := hiff.mpr rfl
          simp only [↓reduceIte]
          split
          · rfl
          · exfalso; exact ‹¬linkReflect M ⟨M, _⟩ = ⟨M - 1, _⟩› hi'
        · have hi' : linkReflect M i ≠ ⟨M - 1, by omega⟩ := fun h => hi (hiff.mp h)
          simp only [hi, ↓reduceIte]
          split
          · exfalso; exact hi' ‹_›
          · rfl
      by_cases hi : i = ⟨M, by omega⟩
      · subst hi
        simp only [↓reduceIte]
        rw [← sumN_mul_left]
        apply sumN_congr; intro j
        rw [hth]; simp only [↓reduceIte]; grind
      · simp only [hi, ↓reduceIte]
        rw [sumN_congr (g := fun _ => (0 : K))]
        · exact sumN_const_zero (2 * M)
        · intro j; rw [hth]; simp [hi]; grind
    rw [hrew, sumN_delta, sumN_split_halfspace]
    have hlow : sumN M (fun u => expKernel M rho ⟨M, by omega⟩ ⟨u.val, by omega⟩ *
        projPlus g ⟨u.val, by omega⟩) = 0 := by
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact sumN_const_zero M
      · intro u
        have hlt : ¬(M ≤ u.val) := by omega
        simp [projPlus, hlt]; grind
    rw [hlow]
    have hhi : sumN M (fun u => expKernel M rho ⟨M, by omega⟩ (posIdx M u) *
        projPlus g (posIdx M u)) =
        sumN M (fun u => powK rho u.val * g (posIdx M u)) := by
      apply sumN_congr; intro u
      have hm : M ≤ (posIdx M u).val := by simp only [posIdx]; omega
      simp only [projPlus, hm, ↓reduceIte]
      have hd : expKernel M rho ⟨M, by omega⟩ (posIdx M u) = powK rho u.val := by
        unfold expKernel natDist posIdx
        have hle : M ≤ M + u.val := by omega
        simp only [hle, ↓reduceIte]
        have hsub : M + u.val - M = u.val := by omega
        rw [hsub]
      rw [hd]
    rw [hhi]; grind
  rw [hplus, hminus, hcross]
  grind

/-- Theorem 2.7: Exact Negative Criterion for Single-Spillover Cross-Plane Interference.
    Whenever `rho < 1`, `B != 0`, and `A = -B`, `rho A^2 + 2 A B + rho B^2 = -2(1 - rho) B^2 < 0`. -/
theorem single_spillover_negative_criterion {rho A B : K}
    (hrho1 : rho < 1) (hB : B ≠ 0) (hAB : A = -B) :
    rho * (A * A) + 2 * (A * B) + rho * (B * B) = -(2 * (1 - rho) * (B * B)) ∧
    rho * (A * A) + 2 * (A * B) + rho * (B * B) < 0 := by
  have heq : rho * (A * A) + 2 * (A * B) + rho * (B * B) = -(2 * (1 - rho) * (B * B)) := by
    rw [hAB]; grind
  refine ⟨heq, ?_⟩
  rw [heq]
  have hB2 : 0 < B * B := by
    by_cases hpos : 0 < B
    · exact mul_pos_K hpos hpos
    · have hneg : 0 < -B := by grind
      have hp := mul_pos_K hneg hneg
      grind
  have h1r : 0 < 1 - rho := by grind
  have h2 : (0 : K) < 2 := by
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
  have hp1 := mul_pos_K h2 h1r
  have hp2 := mul_pos_K hp1 hB2
  grind

/-- Canonical two-site observable supported ONLY on `{M, M+1} ⊂ H_+`:
    `f(M) = 1`, `f(M+1) = -c`, and `0` elsewhere. -/
def twoSiteObs (M : Nat) (c : K) (x : Fin (2 * M)) : K :=
  if x.val = M then 1 else if x.val = M + 1 then -c else 0

theorem twoSiteObs_in_halfspace (M : Nat) (c : K) : InHalfSpacePlus (twoSiteObs M c) := by
  intro x hx
  unfold twoSiteObs
  have h1 : x.val ≠ M := by omega
  have h2 : x.val ≠ M + 1 := by omega
  simp [h1, h2]

/-- Theorem 2.8: Universal Parametric Breakdown of Strict Reflection Positivity under a Single
    Time-Crossing Heat-Kernel Step (Massive Propagator `K_rho`).
    For EVERY `M >= 2`, EVERY `0 < rho < 1`, and EVERY `0 < tau <= 1/2`, there exists an explicit
    two-site observable `f ∈ H_+` supported on `{M, M+1}` such that:
    (a) `0 <= ⟨Theta f, K_rho f⟩` before flow, and
    (b) `⟨Theta(G_tau f), K_rho (G_tau f)⟩ = -2 * (1 - rho) * tau^2 < 0` after ONE single step! -/
theorem universal_time_crossing_rp_breakdown_expKernel {M : Nat} (hM : 2 ≤ M)
    {rho tau : K} (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (htau0 : 0 < tau) (htau1 : 2 * tau ≤ 1) :
    ∃ c : K,
      let f := twoSiteObs M c
      InHalfSpacePlus f ∧
      0 ≤ osForm (expKernel M rho) f f ∧
      osForm (expKernel M rho) (heatStepNeumann tau f) (heatStepNeumann tau f) =
        -(2 * (1 - rho) * (tau * tau)) ∧
      osForm (expKernel M rho) (heatStepNeumann tau f) (heatStepNeumann tau f) < 0 := by
  have hM1 : 1 ≤ M := by omega
  -- Helper: evaluate B = (G_tau f)(M - 1) = tau for any c
  have hB_eval : ∀ c : K, heatStepNeumann tau (twoSiteObs M c) ⟨M - 1, by omega⟩ = tau := by
    intro c
    rw [heatStepNeumann_eval hM1]
    have hnot0 : ¬(M - 1 = 0) := by omega
    have hnotl : ¬(M - 1 = 2 * M - 1) := by omega
    simp only [hnot0, hnotl, ↓reduceDIte]
    unfold twoSiteObs
    have ha : ¬(M - 1 - 1 = M) ∧ ¬(M - 1 - 1 = M + 1) := by omega
    have hb : ¬(M - 1 = M) ∧ ¬(M - 1 = M + 1) := by omega
    have hc : M - 1 + 1 = M := by omega
    simp [ha.1, ha.2, hb.1, hb.2, hc]; grind
  -- Split M = 2 (boundary at M + 1 = 3) vs M >= 3 (interior at M + 1)
  by_cases hM2 : M = 2
  · subst hM2
    let D : K := tau + rho * (1 - tau)
    have hD_pos : 0 < D := by
      have h1mt : 0 < 1 - tau := by grind
      have hp := mul_pos_K hrho0 h1mt
      dsimp only [D]; grind
    have hD_ne : D ≠ 0 := by grind
    let c : K := (1 - tau + rho * tau) * D⁻¹
    refine ⟨c, twoSiteObs_in_halfspace 2 c, expKernel_strict_rp 2 (by grind) _ (twoSiteObs_in_halfspace 2 c), ?_⟩
    have hsp := heatStepNeumann_single_spillover (M := 2) (by omega) tau (twoSiteObs_in_halfspace 2 c)
    rw [expKernel_single_spillover_identity (M := 2) (by omega) rho hsp]
    dsimp only
    have hB : heatStepNeumann tau (twoSiteObs 2 c) ⟨2 - 1, by omega⟩ = tau := hB_eval c
    have hA : sumN 2 (fun u => powK rho u.val * heatStepNeumann tau (twoSiteObs 2 c) (posIdx 2 u)) = -tau := by
      have h2sum : ∀ h : Fin 2 → K, sumN 2 h = h ⟨0, by omega⟩ + h ⟨1, by omega⟩ := by
        intro h; simp [sumN]; grind
      rw [h2sum]
      have hg2 : heatStepNeumann tau (twoSiteObs 2 c) (posIdx 2 ⟨0, by omega⟩) =
                 (1 - 2 * tau) + tau * (-c) := by
        rw [heatStepNeumann_eval (by omega)]
        simp only [posIdx]
        have h0' : ¬(2 + 0 = 0) := by omega
        have hl' : ¬(2 + 0 = 2 * 2 - 1) := by omega
        simp only [h0', hl', ↓reduceDIte]
        unfold twoSiteObs; simp; grind
      have hg3 : heatStepNeumann tau (twoSiteObs 2 c) (posIdx 2 ⟨1, by omega⟩) =
                 tau + (1 - tau) * (-c) := by
        rw [heatStepNeumann_eval (by omega)]
        simp only [posIdx]
        have h0' : ¬(2 + 1 = 0) := by omega
        have hl' : 2 + 1 = 2 * 2 - 1 := by omega
        simp only [h0', hl', ↓reduceDIte]
        unfold twoSiteObs; simp; grind
      rw [hg2, hg3]
      have hp0 : powK rho 0 = 1 := rfl
      have hp1 : powK rho 1 = rho := by simp [powK]; grind
      rw [hp0, hp1]
      have hcD : c * D = 1 - tau + rho * tau := by
        dsimp only [c]
        have hinv : D⁻¹ * D = 1 := by
          have := Lean.Grind.Field.mul_inv_cancel hD_ne; grind
        calc ((1 - tau + rho * tau) * D⁻¹) * D
            = (1 - tau + rho * tau) * (D⁻¹ * D) := by grind
          _ = (1 - tau + rho * tau) * 1 := by rw [hinv]
          _ = 1 - tau + rho * tau := by grind
      dsimp only [D] at hcD
      grind
    rw [hB, hA]
    exact single_spillover_negative_criterion hrho1 (by grind) rfl
  · have hM3 : 3 ≤ M := by omega
    let D : K := tau + rho * (1 - 2 * tau) + rho * rho * tau
    have hD_pos : 0 < D := by
      have h1 := mul_nonneg_K (by grind : 0 ≤ rho) (by grind : 0 ≤ 1 - 2 * tau)
      have h2 := mul_pos_K (mul_pos_K hrho0 hrho0) htau0
      dsimp only [D]; grind
    have hD_ne : D ≠ 0 := by grind
    let c : K := (1 - tau + rho * tau) * D⁻¹
    refine ⟨c, twoSiteObs_in_halfspace M c, expKernel_strict_rp M (by grind) _ (twoSiteObs_in_halfspace M c), ?_⟩
    have hsp := heatStepNeumann_single_spillover hM1 tau (twoSiteObs_in_halfspace M c)
    rw [expKernel_single_spillover_identity hM1 rho hsp]
    dsimp only
    have hB : heatStepNeumann tau (twoSiteObs M c) ⟨M - 1, by omega⟩ = tau := hB_eval c
    -- Evaluate (G_tau f)(M + u) for u = 0, 1, 2, and u >= 3 (= 0!)
    have hg0 : heatStepNeumann tau (twoSiteObs M c) (posIdx M ⟨0, by omega⟩) =
               (1 - 2 * tau) + tau * (-c) := by
      rw [heatStepNeumann_eval hM1]
      simp only [posIdx]
      have h0' : ¬(M + 0 = 0) := by omega
      have hl' : ¬(M + 0 = 2 * M - 1) := by omega
      simp only [h0', hl', ↓reduceDIte]
      have hf_m : twoSiteObs M c ⟨M + 0 - 1, by omega⟩ = 0 := by
        unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
      have hf_0 : twoSiteObs M c ⟨M + 0, by omega⟩ = 1 := by
        unfold twoSiteObs; dsimp; split <;> (try rfl); omega
      have hf_p : twoSiteObs M c ⟨M + 0 + 1, by omega⟩ = -c := by
        unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try rfl); omega
      rw [hf_m, hf_0, hf_p]; grind
    have hg1 : heatStepNeumann tau (twoSiteObs M c) (posIdx M ⟨1, by omega⟩) =
               tau + (1 - 2 * tau) * (-c) := by
      rw [heatStepNeumann_eval hM1]
      simp only [posIdx]
      have h0' : ¬(M + 1 = 0) := by omega
      have hl' : ¬(M + 1 = 2 * M - 1) := by omega
      simp only [h0', hl', ↓reduceDIte]
      have hf_m : twoSiteObs M c ⟨M + 1 - 1, by omega⟩ = 1 := by
        unfold twoSiteObs; dsimp; split <;> (try rfl); omega
      have hf_0 : twoSiteObs M c ⟨M + 1, by omega⟩ = -c := by
        unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try rfl); omega
      have hf_p : twoSiteObs M c ⟨M + 1 + 1, by omega⟩ = 0 := by
        unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
      rw [hf_m, hf_0, hf_p]; grind
    have hg2 : heatStepNeumann tau (twoSiteObs M c) (posIdx M ⟨2, by omega⟩) =
               tau * (-c) := by
      rw [heatStepNeumann_eval hM1]
      simp only [posIdx]
      have h0' : ¬(M + 2 = 0) := by omega
      simp only [h0', ↓reduceDIte]
      by_cases hl' : M + 2 = 2 * M - 1
      · simp only [hl', ↓reduceDIte]
        have hf_a : twoSiteObs M c ⟨2 * M - 2, by omega⟩ = -c := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try rfl); omega
        have hf_b : twoSiteObs M c ⟨2 * M - 1, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        rw [hf_a, hf_b]; grind
      · simp only [hl', ↓reduceDIte]
        have hf_m : twoSiteObs M c ⟨M + 2 - 1, by omega⟩ = -c := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try rfl); omega
        have hf_0 : twoSiteObs M c ⟨M + 2, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        have hf_p : twoSiteObs M c ⟨M + 2 + 1, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        rw [hf_m, hf_0, hf_p]; grind
    have hghi : ∀ u : Fin M, 3 ≤ u.val → heatStepNeumann tau (twoSiteObs M c) (posIdx M u) = 0 := by
      intro u hu
      rw [heatStepNeumann_eval hM1]
      simp only [posIdx]
      have h0' : ¬(M + u.val = 0) := by omega
      simp only [h0', ↓reduceDIte]
      by_cases hl' : M + u.val = 2 * M - 1
      · simp only [hl', ↓reduceDIte]
        have hf_a : twoSiteObs M c ⟨2 * M - 2, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        have hf_b : twoSiteObs M c ⟨2 * M - 1, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        rw [hf_a, hf_b]; grind
      · simp only [hl', ↓reduceDIte]
        have hf_m : twoSiteObs M c ⟨M + u.val - 1, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        have hf_0 : twoSiteObs M c ⟨M + u.val, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        have hf_p : twoSiteObs M c ⟨M + u.val + 1, by omega⟩ = 0 := by
          unfold twoSiteObs; dsimp; split <;> (try omega); split <;> (try omega); rfl
        rw [hf_m, hf_0, hf_p]; grind
    have hA : sumN M (fun u => powK rho u.val * heatStepNeumann tau (twoSiteObs M c) (posIdx M u)) = -tau := by
      let u0 : Fin M := ⟨0, by omega⟩
      let u1 : Fin M := ⟨1, by omega⟩
      let u2 : Fin M := ⟨2, by omega⟩
      have hsplit3 : sumN M (fun u => powK rho u.val * heatStepNeumann tau (twoSiteObs M c) (posIdx M u)) =
          sumN M (fun u =>
            (if u = u0 then powK rho 0 * heatStepNeumann tau (twoSiteObs M c) (posIdx M u0) else 0) +
            ((if u = u1 then powK rho 1 * heatStepNeumann tau (twoSiteObs M c) (posIdx M u1) else 0) +
             (if u = u2 then powK rho 2 * heatStepNeumann tau (twoSiteObs M c) (posIdx M u2) else 0))) := by
        apply sumN_congr; intro u
        by_cases h0 : u = u0
        · subst h0
          have h01 : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; simp [u0, u1] at this
          have h02 : u0 ≠ u2 := by intro h; have := congrArg Fin.val h; simp [u0, u2] at this
          simp [h01, h02]; grind
        · by_cases h1 : u = u1
          · subst h1
            have h12 : u1 ≠ u2 := by intro h; have := congrArg Fin.val h; simp [u1, u2] at this
            simp [h0, h12]; grind
          · by_cases h2 : u = u2
            · subst h2; simp [h0, h1]; grind
            · have hge3 : 3 ≤ u.val := by
                have hv0 : u.val ≠ 0 := fun hv => h0 (Fin.ext hv)
                have hv1 : u.val ≠ 1 := fun hv => h1 (Fin.ext hv)
                have hv2 : u.val ≠ 2 := fun hv => h2 (Fin.ext hv)
                omega
              simp [h0, h1, h2, hghi u hge3]; grind
      rw [hsplit3, sumN_add, sumN_add, sumN_delta, sumN_delta, sumN_delta, hg0, hg1, hg2]
      have hp0 : powK rho 0 = 1 := rfl
      have hp1 : powK rho 1 = rho := by simp [powK]; grind
      have hp2 : powK rho 2 = rho * rho := by simp [powK]; grind
      rw [hp0, hp1, hp2]
      have hcD : c * D = 1 - tau + rho * tau := by
        dsimp only [c]
        have hinv : D⁻¹ * D = 1 := by
          have := Lean.Grind.Field.mul_inv_cancel hD_ne; grind
        calc ((1 - tau + rho * tau) * D⁻¹) * D
            = (1 - tau + rho * tau) * (D⁻¹ * D) := by grind
          _ = (1 - tau + rho * tau) * 1 := by rw [hinv]
          _ = 1 - tau + rho * tau := by grind
      dsimp only [D] at hcD
      grind
    rw [hB, hA]
    exact single_spillover_negative_criterion hrho1 (by grind) rfl

/-- Theorem 2.9: Concrete Integer/Rational Witness of Strict RP Violation on `2*M = 4` sites
    for `K_{1/2}`, `tau = 1/4`, and `f = (0, 0, 5, -7)`:
    before flow `⟨Theta f, K_{1/2} f⟩ = 9/8 > 0`; after ONE step `G_{1/4}`, `⟨Theta(G_{1/4} f), K_{1/2}(G_{1/4} f)⟩ = -25/16 < 0`. -/
theorem witness_expKernel_M2_concrete :
    let rho : Rat := 1 / 2
    let tau : Rat := 1 / 4
    let f : Fin (2 * 2) → Rat := fun x =>
      if x.val = 2 then 5 else if x.val = 3 then -7 else 0
    InHalfSpacePlus f ∧
    osForm (expKernel 2 rho) f f = 9 / 8 ∧
    osForm (expKernel 2 rho) (heatStepNeumann tau f) (heatStepNeumann tau f) = -(25 / 16) ∧
    osForm (expKernel 2 rho) (heatStepNeumann tau f) (heatStepNeumann tau f) < 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h2 : x.val ≠ 2 := by omega
    have h3 : x.val ≠ 3 := by omega
    simp [h2, h3]
  · simp [osForm, expKernel, thetaAct, linkReflect, natDist, powK, sumN]; grind
  · simp [osForm, expKernel, heatStepNeumann, heatMatNeumann, matVec, thetaAct, linkReflect, natDist, powK, sumN]; grind
  · simp [osForm, expKernel, heatStepNeumann, heatMatNeumann, matVec, thetaAct, linkReflect, natDist, powK, sumN]; grind

/-- Theorem 2.10: Universal Time-Crossing RP Breakdown for the Ultralocal Kernel `W = I`.
    For EVERY `M >= 2` and EVERY `0 < tau <= 1/2`, the two-site observable `f(M) = 1, f(M+1) = -1/tau`
    has `⟨Theta f, I f⟩ = 0` before flow, and `⟨Theta(G_tau f), I (G_tau f)⟩ = -4 * tau^2 < 0` after ONE step! -/
theorem universal_time_crossing_rp_breakdown_ultralocal {M : Nat} (hM : 2 ≤ M)
    {tau : K} (htau0 : 0 < tau) (_htau1 : 2 * tau ≤ 1) :
    let f := twoSiteObs M tau⁻¹
    InHalfSpacePlus f ∧
    osForm (ultralocalKernel M) f f = 0 ∧
    osForm (ultralocalKernel M) (heatStepNeumann tau f) (heatStepNeumann tau f) = -(4 * (tau * tau)) ∧
    osForm (ultralocalKernel M) (heatStepNeumann tau f) (heatStepNeumann tau f) < 0 := by
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have htau_ne : tau ≠ 0 := by grind
  have hinv : tau * tau⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel htau_ne
  refine ⟨twoSiteObs_in_halfspace M tau⁻¹, ?_, ?_⟩
  · -- Before flow, ultralocal osForm is identically 0 on H_+
    rw [osForm_halfspace_block_eq _ (twoSiteObs_in_halfspace M tau⁻¹) (twoSiteObs_in_halfspace M tau⁻¹)]
    rw [sumN_congr (g := fun _ => (0 : K))]
    · exact sumN_const_zero M
    · intro u
      rw [sumN_congr (g := fun _ => (0 : K))]
      · exact sumN_const_zero M
      · intro v
        have hne : linkReflect M (posIdx M u) ≠ posIdx M v := by
          intro hc; have := congrArg Fin.val hc; simp only [linkReflect, posIdx] at this; omega
        simp [ultralocalKernel, hne]; grind
  · -- After 1 step: only pairs (i, i) with theta(g)(i) * g(i) != 0 are i = M - 1 and i = M!
    have hsp := heatStepNeumann_single_spillover hM1 tau (twoSiteObs_in_halfspace M tau⁻¹)
    have hform : osForm (ultralocalKernel M) (heatStepNeumann tau (twoSiteObs M tau⁻¹))
                        (heatStepNeumann tau (twoSiteObs M tau⁻¹)) =
                 2 * heatStepNeumann tau (twoSiteObs M tau⁻¹) ⟨M - 1, by omega⟩ *
                     heatStepNeumann tau (twoSiteObs M tau⁻¹) ⟨M, by omega⟩ := by
      unfold osForm
      have hdiag : ∀ i : Fin (2 * M),
          sumN (2 * M) (fun j =>
            thetaAct (heatStepNeumann tau (twoSiteObs M tau⁻¹)) i *
            ultralocalKernel M i j *
            heatStepNeumann tau (twoSiteObs M tau⁻¹) j) =
          thetaAct (heatStepNeumann tau (twoSiteObs M tau⁻¹)) i *
          heatStepNeumann tau (twoSiteObs M tau⁻¹) i := by
        intro i
        have h1 : sumN (2 * M) (fun j =>
            thetaAct (heatStepNeumann tau (twoSiteObs M tau⁻¹)) i *
            ultralocalKernel M i j *
            heatStepNeumann tau (twoSiteObs M tau⁻¹) j) =
            sumN (2 * M) (fun j =>
              if j = i then
                thetaAct (heatStepNeumann tau (twoSiteObs M tau⁻¹)) i *
                heatStepNeumann tau (twoSiteObs M tau⁻¹) i
              else 0) := by
          apply sumN_congr; intro j
          unfold ultralocalKernel
          by_cases hji : j = i
          · subst hji; simp; grind
          · have hij : i ≠ j := fun h => hji h.symm
            simp [hij, hji]; grind
        rw [h1, sumN_delta]
      rw [sumN_congr hdiag]
      let im : Fin (2 * M) := ⟨M - 1, by omega⟩
      let ip : Fin (2 * M) := ⟨M, by omega⟩
      have htwo : sumN (2 * M) (fun i =>
          thetaAct (heatStepNeumann tau (twoSiteObs M tau⁻¹)) i *
          heatStepNeumann tau (twoSiteObs M tau⁻¹) i) =
          sumN (2 * M) (fun i =>
            (if i = im then heatStepNeumann tau (twoSiteObs M tau⁻¹) ip *
                            heatStepNeumann tau (twoSiteObs M tau⁻¹) im else 0) +
            (if i = ip then heatStepNeumann tau (twoSiteObs M tau⁻¹) im *
                            heatStepNeumann tau (twoSiteObs M tau⁻¹) ip else 0)) := by
        apply sumN_congr; intro i
        by_cases him : i = im
        · subst him
          have hne : im ≠ ip := by intro h; have := congrArg Fin.val h; simp [im, ip] at this; omega
          have href : linkReflect M im = ip := by apply Fin.ext; simp [linkReflect, im, ip]; omega
          simp only [thetaAct, href, hne, ↓reduceIte]; grind
        · by_cases hip : i = ip
          · subst hip
            have href : linkReflect M ip = im := by apply Fin.ext; simp [linkReflect, im, ip]; omega
            simp only [thetaAct, href, him, ↓reduceIte]; grind
          · simp only [him, hip, ↓reduceIte]
            by_cases hlt : i.val + 1 < M
            · rw [hsp i hlt]; grind
            · have hge : M < i.val := by
                have hv1 : i.val ≠ M - 1 := fun h => him (Fin.ext h)
                have hv2 : i.val ≠ M := fun h => hip (Fin.ext h)
                omega
              have hreflt : (linkReflect M i).val + 1 < M := by simp only [linkReflect]; omega
              unfold thetaAct
              rw [hsp (linkReflect M i) hreflt]; grind
      rw [htwo, sumN_add, sumN_delta, sumN_delta]; grind
    have hgm : heatStepNeumann tau (twoSiteObs M tau⁻¹) ⟨M - 1, by omega⟩ = tau := by
      rw [heatStepNeumann_eval hM1]
      have h0 : ¬(M - 1 = 0) := by omega
      have hl : ¬(M - 1 = 2 * M - 1) := by omega
      simp only [h0, hl, ↓reduceDIte]
      unfold twoSiteObs
      have ha : ¬(M - 1 - 1 = M) ∧ ¬(M - 1 - 1 = M + 1) := by omega
      have hb : ¬(M - 1 = M) ∧ ¬(M - 1 = M + 1) := by omega
      have hc : M - 1 + 1 = M := by omega
      simp [ha.1, ha.2, hb.1, hb.2, hc]; grind
    have hgp : heatStepNeumann tau (twoSiteObs M tau⁻¹) ⟨M, by omega⟩ = -(2 * tau) := by
      rw [heatStepNeumann_eval hM1]
      have h0 : ¬(M = 0) := by omega
      have hl : ¬(M = 2 * M - 1) := by omega
      simp only [h0, hl, ↓reduceDIte]
      unfold twoSiteObs
      have ha : ¬(M - 1 = M) ∧ ¬(M - 1 = M + 1) := by omega
      have hc : ¬(M + 1 = M) := by omega
      simp [ha.1, ha.2]
      calc tau * 0 + (1 - 2 * tau) * 1 + tau * -tau⁻¹
          = (1 - 2 * tau) - (tau * tau⁻¹) := by grind
        _ = (1 - 2 * tau) - 1 := by rw [hinv]
        _ = -(2 * tau) := by grind
    rw [hform, hgm, hgp]
    have heq : 2 * tau * -(2 * tau) = -(4 * (tau * tau)) := by grind
    refine ⟨heq, ?_⟩
    rw [heq]
    have h4 : (0 : K) < 4 := by
      have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one; grind
    have ht2 := mul_pos_K htau0 htau0
    have hp := mul_pos_K h4 ht2
    grind

/-- Theorem 2.11: Concrete Integer Witness for Ultralocal Kernel (`M = 2`, `tau = 1/4`, `f = (0,0,1,-4)`). -/
theorem witness_ultralocal_M2_integer :
    let tau : Rat := 1 / 4
    let f : Fin (2 * 2) → Rat := fun x =>
      if x.val = 2 then 1 else if x.val = 3 then -4 else 0
    InHalfSpacePlus f ∧
    osForm (ultralocalKernel 2) f f = 0 ∧
    osForm (ultralocalKernel 2) (heatStepNeumann tau f) (heatStepNeumann tau f) = -(1 / 4) ∧
    osForm (ultralocalKernel 2) (heatStepNeumann tau f) (heatStepNeumann tau f) < 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h2 : x.val ≠ 2 := by omega
    have h3 : x.val ≠ 3 := by omega
    simp [h2, h3]
  · simp [osForm, ultralocalKernel, thetaAct, linkReflect, sumN]; grind
  · simp [osForm, ultralocalKernel, heatStepNeumann, heatMatNeumann, matVec, thetaAct, linkReflect, sumN]; grind
  · simp [osForm, ultralocalKernel, heatStepNeumann, heatMatNeumann, matVec, thetaAct, linkReflect, sumN]; grind

/-- Theorem 2.12: Periodic-Torus Single-Step Wrap-Around RP Breakdown at `t = 2M - 1` (`M = 3`, `tau = 1/4`).
    Even though `f = (0, 0, 0, 0, -4, 1)` is supported at distance `>= 2` from the central cut `t = 2.5`
    (so Neumann flow preserves strict RP!), periodic flow wraps across the torus boundary `5 -> 0`
    in ONE step and breaks strict RP: `⟨Theta(G_{1/4}^{per} f), I (G_{1/4}^{per} f)⟩ = -1/4 < 0`!
    This directly proves that Version 1's one-sided support condition `x_0 > delta` fails on the torus. -/
theorem witness_periodic_wrap_single_step_breakdown :
    let tau : Rat := 1 / 4
    let f : Fin (2 * 3) → Rat := fun x =>
      if x.val = 4 then -4 else if x.val = 5 then 1 else 0
    InHalfSpacePlus f ∧
    osForm (ultralocalKernel 3) (heatStepNeumann tau f) (heatStepNeumann tau f) = 0 ∧
    osForm (ultralocalKernel 3) (heatStepPeriodic tau f) (heatStepPeriodic tau f) = -(1 / 4) ∧
    osForm (ultralocalKernel 3) (heatStepPeriodic tau f) (heatStepPeriodic tau f) < 0 := by
  dsimp only
  let tau : Rat := 1 / 4
  let f : Fin (2 * 3) → Rat := fun x =>
    if x.val = 4 then -4 else if x.val = 5 then 1 else 0
  have hf : InHalfSpacePlus f := by
    intro x hx
    have h4 : x.val ≠ 4 := by omega
    have h5 : x.val ≠ 5 := by omega
    simp [f, h4, h5]
  have hgn_plus : InHalfSpacePlus (heatStepNeumann tau f) := by
    intro x hx
    rw [heatStepNeumann_eval (by omega)]
    split
    · simp [f]; grind
    · split
      · omega
      · have h1 : (⟨x.val - 1, by omega⟩ : Fin 6).val ≠ 4 ∧ (⟨x.val - 1, by omega⟩ : Fin 6).val ≠ 5 := by dsimp; omega
        have h2 : x.val ≠ 4 ∧ x.val ≠ 5 := by omega
        have h3 : (⟨x.val + 1, by omega⟩ : Fin 6).val ≠ 4 ∧ (⟨x.val + 1, by omega⟩ : Fin 6).val ≠ 5 := by dsimp; omega
        simp [f, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]; grind
  have hgn0 : osForm (ultralocalKernel 3) (heatStepNeumann tau f) (heatStepNeumann tau f) = 0 := by
    rw [osForm_halfspace_block_eq _ hgn_plus hgn_plus]
    rw [sumN_congr (g := fun _ => (0 : Rat))]
    · exact sumN_const_zero 3
    · intro u
      rw [sumN_congr (g := fun _ => (0 : Rat))]
      · exact sumN_const_zero 3
      · intro v
        have hne : linkReflect 3 (posIdx 3 u) ≠ posIdx 3 v := by
          intro hc; have := congrArg Fin.val hc; simp only [linkReflect, posIdx] at this; omega
        simp [ultralocalKernel, hne]
  have hgp_eq : heatStepPeriodic tau f =
      fun x : Fin (2 * 3) =>
        if x.val = 0 then 1 / 4
        else if x.val = 3 then -1
        else if x.val = 4 then -(7 / 4)
        else if x.val = 5 then -(1 / 2)
        else 0 := by
    funext x
    match x with
    | ⟨0, _⟩ => simp [heatStepPeriodic, heatMatPeriodic, matVec, f, tau, sumN]; grind
    | ⟨1, _⟩ => simp [heatStepPeriodic, heatMatPeriodic, matVec, f, tau, sumN]; grind
    | ⟨2, _⟩ => simp [heatStepPeriodic, heatMatPeriodic, matVec, f, tau, sumN]; grind
    | ⟨3, _⟩ => simp [heatStepPeriodic, heatMatPeriodic, matVec, f, tau, sumN]; grind
    | ⟨4, _⟩ => simp [heatStepPeriodic, heatMatPeriodic, matVec, f, tau, sumN]; grind
    | ⟨5, _⟩ => simp [heatStepPeriodic, heatMatPeriodic, matVec, f, tau, sumN]; grind
    | ⟨n + 6, h⟩ => omega
  have hper_val : osForm (ultralocalKernel 3) (heatStepPeriodic tau f) (heatStepPeriodic tau f) = -(1 / 4) := by
    rw [hgp_eq]
    have hdiag : ∀ (v : Fin (2 * 3) → Rat),
        osForm (ultralocalKernel 3) v v =
        sumN (2 * 3) (fun i => thetaAct v i * v i) := by
      intro v; unfold osForm
      apply sumN_congr; intro i
      have h1 : sumN (2 * 3) (fun j => thetaAct v i * ultralocalKernel 3 i j * v j) =
                sumN (2 * 3) (fun j => if j = i then thetaAct v i * v i else 0) := by
        apply sumN_congr; intro j; unfold ultralocalKernel
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := fun h => hji h.symm; simp [hij, hji]
      rw [h1, sumN_delta]
    have hsum6 : ∀ (h : Fin (2 * 3) → Rat),
        sumN (2 * 3) h =
        h ⟨0, by omega⟩ + h ⟨1, by omega⟩ + h ⟨2, by omega⟩ +
        h ⟨3, by omega⟩ + h ⟨4, by omega⟩ + h ⟨5, by omega⟩ := by
      intro h; simp [sumN]; grind
    rw [hdiag, hsum6]
    simp [thetaAct, linkReflect]; grind
  exact ⟨hf, hgn0, hper_val, by rw [hper_val]; grind⟩

/-- Theorem 2.13: Multi-Step Finite-Speed-vs.-Breakdown Transition at Distance `R = 2` (`M = 3`).
    For `f = (0, 0, 0, 0, 24, -37)` supported at `{4, 5}` (distance `2` from the reflection plane `t = 2.5`),
    under `G_{1/4}` and massive propagator `K_{1/2}`:
    (a) At `m = 1` step (`m < R`), ZERO mass crosses the cut and strict RP holds (`= 961/512 > 0`);
    (b) At `m = 2` steps (`m = R`), mass crosses into `t = 2` and strict RP BREAKS (`= -9/4 < 0`)! -/
theorem witness_multistep_R2_transition :
    let rho : Rat := 1 / 2
    let tau : Rat := 1 / 4
    let f : Fin (2 * 3) → Rat := fun x =>
      if x.val = 4 then 24 else if x.val = 5 then -37 else 0
    InHalfSpacePlus f ∧
    osForm (expKernel 3 rho) (heatIterNeumann tau 1 f) (heatIterNeumann tau 1 f) = 961 / 512 ∧
    osForm (expKernel 3 rho) (heatIterNeumann tau 2 f) (heatIterNeumann tau 2 f) = -(9 / 4) ∧
    osForm (expKernel 3 rho) (heatIterNeumann tau 2 f) (heatIterNeumann tau 2 f) < 0 := by
  dsimp only
  let rho : Rat := 1 / 2
  let tau : Rat := 1 / 4
  let f : Fin (2 * 3) → Rat := fun x =>
    if x.val = 4 then 24 else if x.val = 5 then -37 else 0
  have hf : InHalfSpacePlus f := by
    intro x hx
    have h4 : x.val ≠ 4 := by omega
    have h5 : x.val ≠ 5 := by omega
    simp [f, h4, h5]
  let g1 : Fin (2 * 3) → Rat := fun x =>
    if x.val = 3 then 6 else if x.val = 4 then 11 / 4 else if x.val = 5 then -(87 / 4) else 0
  have hg1 : heatIterNeumann tau 1 f = g1 := by
    funext x
    change heatStepNeumann tau f x = g1 x
    rw [heatStepNeumann_eval (by omega)]
    match x with
    | ⟨0, _⟩ => simp [f, g1, tau]; grind
    | ⟨1, _⟩ => simp [f, g1, tau]; grind
    | ⟨2, _⟩ => simp [f, g1, tau]; grind
    | ⟨3, _⟩ => simp [f, g1, tau]; grind
    | ⟨4, _⟩ => simp [f, g1, tau]; grind
    | ⟨5, _⟩ => simp [f, g1, tau]; grind
    | ⟨n + 6, h⟩ => omega
  let g2 : Fin (2 * 3) → Rat := fun x =>
    if x.val = 2 then 3 / 2
    else if x.val = 3 then 59 / 16
    else if x.val = 4 then -(41 / 16)
    else if x.val = 5 then -(125 / 8)
    else 0
  have hg2 : heatIterNeumann tau 2 f = g2 := by
    have hstep : heatIterNeumann tau 2 f = heatStepNeumann tau g1 := by
      change heatStepNeumann tau (heatIterNeumann tau 1 f) = heatStepNeumann tau g1
      rw [hg1]
    rw [hstep]
    funext x
    rw [heatStepNeumann_eval (by omega)]
    match x with
    | ⟨0, _⟩ => simp [g1, g2, tau]; grind
    | ⟨1, _⟩ => simp [g1, g2, tau]; grind
    | ⟨2, _⟩ => simp [g1, g2, tau]; grind
    | ⟨3, _⟩ => simp [g1, g2, tau]; grind
    | ⟨4, _⟩ => simp [g1, g2, tau]; grind
    | ⟨5, _⟩ => simp [g1, g2, tau]; grind
    | ⟨n + 6, h⟩ => omega
  have hv1 : osForm (expKernel 3 rho) (heatIterNeumann tau 1 f) (heatIterNeumann tau 1 f) = 961 / 512 := by
    rw [hg1]
    have hg1_plus : InHalfSpacePlus g1 := by
      intro x hx
      have h3 : x.val ≠ 3 := by omega
      have h4 : x.val ≠ 4 := by omega
      have h5 : x.val ≠ 5 := by omega
      simp [g1, h3, h4, h5]
    rw [expKernel_osForm_eq 3 rho hg1_plus]
    simp [g1, rho, posIdx, powK, sumN]; grind
  have hv2 : osForm (expKernel 3 rho) (heatIterNeumann tau 2 f) (heatIterNeumann tau 2 f) = -(9 / 4) := by
    rw [hg2]
    have hg2_sp : SingleSpillover g2 := by
      intro x hx
      have h2 : x.val ≠ 2 := by omega
      have h3 : x.val ≠ 3 := by omega
      have h4 : x.val ≠ 4 := by omega
      have h5 : x.val ≠ 5 := by omega
      simp [g2, h2, h3, h4, h5]
    rw [expKernel_single_spillover_identity (M := 3) (by omega) rho hg2_sp]
    simp [g2, rho, posIdx, powK, sumN]; grind
  exact ⟨hf, hv1, hv2, by rw [hv2]; grind⟩

end TimeCrossingBreakdownTheorems

end AlmostRPFlow
