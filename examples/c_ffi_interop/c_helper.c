// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Stag Language Contributors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include <stdint.h>
#include <stdlib.h>

typedef struct {
    float x;
    float y;
} Vec2C;

typedef struct {
    int64_t id;
    double weight;
    int64_t flags;
} ItemC;

struct CounterCtx {
    int64_t total;
    int32_t steps;
};

int64_t g_ffi_scale = 2;

Vec2C c_add_vec2(Vec2C a, Vec2C b) {
    Vec2C r = { a.x + b.x, a.y + b.y };
    return r;
}

ItemC c_transform_item(ItemC it, ItemC (*cb)(ItemC)) {
    ItemC out = cb(it);
    out.id *= g_ffi_scale;
    return out;
}

struct CounterCtx *c_counter_create(int64_t initial) {
    struct CounterCtx *c = (struct CounterCtx *)malloc(sizeof(struct CounterCtx));
    if (c) {
        c->total = initial;
        c->steps = 0;
    }
    return c;
}

void c_counter_push(struct CounterCtx *c, int64_t v) {
    if (c) {
        c->total += v;
        c->steps += 1;
    }
}

int64_t c_counter_result(const struct CounterCtx *c) {
    return c ? (c->total + (int64_t)c->steps) : 0;
}

void c_counter_destroy(struct CounterCtx *c) {
    free(c);
}
