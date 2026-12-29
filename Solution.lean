/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 954 — Lower Bound for Rosen's Sequence

Proof of `Erdos954.erdos_954.variants.lower`: for Rosen's sequence $0 = a_0 < a_1 < a_2 < \cdots$,
the number of pairs $(i, j)$ with $0 \le i \le j \le x$, $j \ge 1$, and $a_i + a_j \le x$ is at
least $x$ for every $x \in \mathbb{N}$ (Erdős, 1977).
-/

@[expose] public section

namespace Erdos954

/-- `pairCount a m n` is the number of pairs `(i, j)` with `0 ≤ i ≤ j ≤ m`, `1 ≤ j` and
`a i + a j ≤ n`. -/
def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card

/-- Stage `k` of the construction of Rosen's sequence: `rosenAux k i = a_i` for `i ≤ k + 1`. -/
noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

/-- Rosen's sequence $a_0=0$, $a_1=1$, $a_{k+1}=\min\{n : \#\{(i,j) : 0\le i\le j\le k,\ j\ge 1,
a_i+a_j\le n\} < n\}$. -/
noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

/-- The number of solutions of $a_i+a_j\le x$ with $0\le i\le j$ and $j\ge 1$, over the whole
sequence `rosen`. -/
noncomputable def solutionCount (x : ℕ) : ℕ := pairCount rosen x x

section Helpers

private lemma rosenAux_stable {k m i : ℕ} (hkm : k ≤ m) (hi : i ≤ k + 1) :
    rosenAux m i = rosenAux k i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hne : i ≠ m + 2 := by omega
    simp [rosenAux, hne, ih]

private lemma rosenAux_eq_rosen {k i : ℕ} (hi : i ≤ k + 1) :
    rosenAux k i = rosen i := by
  unfold rosen
  by_cases hik : i ≤ k
  · exact @rosenAux_stable i k i hik (by omega)
  · have hi_eq : i = k + 1 := by omega
    subst hi_eq
    exact (@rosenAux_stable k (k + 1) (k + 1) (Nat.le_succ k) le_rfl).symm

private lemma pairCount_congr {a b : ℕ → ℕ} {m n : ℕ}
    (h : ∀ i ≤ m, a i = b i) : pairCount a m n = pairCount b m n := by
  unfold pairCount
  congr 1
  refine Finset.filter_congr ?_
  intro p hp
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

private lemma rosen_add_two (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
  have h1 : rosen (k + 2) = rosenAux (k + 1) (k + 2) := (rosenAux_eq_rosen le_rfl).symm
  rw [h1]
  simp only [rosenAux, ↓reduceIte]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [pairCount_congr (fun i hi => rosenAux_eq_rosen hi)]

private lemma pairCount_le_sq (a : ℕ → ℕ) (m n : ℕ) :
    pairCount a m n ≤ (m + 1) ^ 2 := by
  unfold pairCount
  calc
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter _).card
        ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) ^ 2 := by simp [sq]

private lemma pairCount_mono_right (a : ℕ → ℕ) (m : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    pairCount a m n₁ ≤ pairCount a m n₂ := by
  unfold pairCount
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, le_trans hp.2.2.2 h⟩

private lemma pairCount_mono_left (a : ℕ → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (n : ℕ) :
    pairCount a m₁ n ≤ pairCount a m₂ n := by
  unfold pairCount
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

private lemma pairCount_succ_ge (k : ℕ) :
    pairCount rosen k (rosen (k + 1)) + 1 ≤ pairCount rosen (k + 1) (rosen (k + 1)) := by
  unfold pairCount
  let S₁ := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 1)
  let S₂ := (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 1)
  have hmem : (0, k + 1) ∈ S₂ := by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h0 : rosen 0 = 0 := by decide
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, ?_⟩
    simp [h0]
  have hnotmem : (0, k + 1) ∉ S₁ := by
    intro h
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h
    omega
  have hsub : insert (0, k + 1) S₁ ⊆ S₂ := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp1
    · exact hmem
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp1 ⊢
      exact ⟨⟨by omega, by omega⟩, hp1.2⟩
  calc
    S₁.card + 1 = (insert (0, k + 1) S₁).card := (Finset.card_insert_of_notMem hnotmem).symm
    _ ≤ S₂.card := Finset.card_le_card hsub

private lemma le_pairCount_of_lt_rosen {k x : ℕ} (hx : x < rosen (k + 2)) :
    x ≤ pairCount rosen (k + 1) x := by
  rw [rosen_add_two] at hx
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge (Nat.sInf_le (show x ∈ {n : ℕ | pairCount rosen (k + 1) n < n} from hlt)) hx

private lemma rosen_strictMono : StrictMono rosen := by
  apply strictMono_nat_of_lt_succ
  intro k
  match k with
  | 0 => decide
  | 1 =>
    show rosen 1 < rosen 2
    have h1 : rosen 1 = 1 := by decide
    have h2 : rosen 2 = 3 := by
      show sInf {n : ℕ | pairCount (rosenAux 0) 1 n < n} = 3
      exact IsLeast.csInf_eq (by decide)
    omega
  | k + 2 =>
    have hnonempty : {n : ℕ | pairCount rosen (k + 2) n < n}.Nonempty := by
      refine ⟨(k + 2 + 1) ^ 2 + 1, ?_⟩
      exact Nat.lt_succ_of_le (pairCount_le_sq rosen (k + 2) ((k + 2 + 1) ^ 2 + 1))
    rw [rosen_add_two (k + 1)]
    have hmem : pairCount rosen (k + 2) (sInf {n : ℕ | pairCount rosen (k + 2) n < n}) <
        sInf {n : ℕ | pairCount rosen (k + 2) n < n} := Nat.sInf_mem hnonempty
    by_contra hle
    push Not at hle
    set m := sInf {n : ℕ | pairCount rosen (k + 2) n < n}
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 : m ≤ pairCount rosen (k + 1) m := le_pairCount_of_lt_rosen hlt
      have h2 : pairCount rosen (k + 1) m ≤ pairCount rosen (k + 2) m :=
        pairCount_mono_left rosen (Nat.le_succ (k + 1)) m
      omega
    · rw [heq] at hmem
      have hpos : 0 < rosen (k + 2) := by
        have hmem0 : pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
          rw [rosen_add_two]
          have hne0 : {n : ℕ | pairCount rosen (k + 1) n < n}.Nonempty :=
            ⟨(k + 1 + 1) ^ 2 + 1,
              Nat.lt_succ_of_le (pairCount_le_sq rosen (k + 1) ((k + 1 + 1) ^ 2 + 1))⟩
          exact Nat.sInf_mem hne0
        omega
      have hprev : rosen (k + 2) - 1 ≤ pairCount rosen (k + 1) (rosen (k + 2) - 1) :=
        le_pairCount_of_lt_rosen (by omega)
      have hmono : pairCount rosen (k + 1) (rosen (k + 2) - 1) ≤
          pairCount rosen (k + 1) (rosen (k + 2)) :=
        pairCount_mono_right rosen (k + 1) (Nat.sub_le _ _)
      have hsucc : pairCount rosen (k + 1) (rosen (k + 2)) + 1 ≤
          pairCount rosen (k + 2) (rosen (k + 2)) := pairCount_succ_ge (k + 1)
      omega

end Helpers

/--
The number of solutions to $a_i+a_j\leq x$ is always at least $x$ by construction
[Er77c, p. 71].
-/
theorem erdos_954.variants.lower : ∀ x : ℕ, x ≤ solutionCount x := by
  intro x
  cases x with
  | zero => exact Nat.zero_le _
  | succ x =>
    have hlt : x + 1 < rosen (x + 2) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (x + 1)) (rosen_strictMono.id_le (x + 2))
    exact le_pairCount_of_lt_rosen hlt

end Erdos954
